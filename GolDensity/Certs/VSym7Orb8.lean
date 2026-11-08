import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 72..80. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_72_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 0 96 (by decide +kernel)
theorem orb_72_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 96 192 (by decide +kernel)
theorem orb_72_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 192 288 (by decide +kernel)
theorem orb_72_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 288 384 (by decide +kernel)
theorem orb_72_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 384 480 (by decide +kernel)
theorem orb_72_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 480 576 (by decide +kernel)
theorem orb_72_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 576 672 (by decide +kernel)
theorem orb_72_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 72 = true :=
  VSym.of_range' (f := fun i => d.orb i 72) 672 687 (by decide +kernel)
theorem orb_73_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 0 96 (by decide +kernel)
theorem orb_73_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 96 192 (by decide +kernel)
theorem orb_73_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 192 288 (by decide +kernel)
theorem orb_73_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 288 384 (by decide +kernel)
theorem orb_73_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 384 480 (by decide +kernel)
theorem orb_73_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 480 576 (by decide +kernel)
theorem orb_73_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 576 672 (by decide +kernel)
theorem orb_73_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 73 = true :=
  VSym.of_range' (f := fun i => d.orb i 73) 672 687 (by decide +kernel)
theorem orb_74_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 0 96 (by decide +kernel)
theorem orb_74_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 96 192 (by decide +kernel)
theorem orb_74_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 192 288 (by decide +kernel)
theorem orb_74_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 288 384 (by decide +kernel)
theorem orb_74_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 384 480 (by decide +kernel)
theorem orb_74_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 480 576 (by decide +kernel)
theorem orb_74_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 576 672 (by decide +kernel)
theorem orb_74_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 74 = true :=
  VSym.of_range' (f := fun i => d.orb i 74) 672 687 (by decide +kernel)
theorem orb_75_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 0 96 (by decide +kernel)
theorem orb_75_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 96 192 (by decide +kernel)
theorem orb_75_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 192 288 (by decide +kernel)
theorem orb_75_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 288 384 (by decide +kernel)
theorem orb_75_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 384 480 (by decide +kernel)
theorem orb_75_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 480 576 (by decide +kernel)
theorem orb_75_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 576 672 (by decide +kernel)
theorem orb_75_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 75 = true :=
  VSym.of_range' (f := fun i => d.orb i 75) 672 687 (by decide +kernel)
theorem orb_76_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 0 96 (by decide +kernel)
theorem orb_76_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 96 192 (by decide +kernel)
theorem orb_76_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 192 288 (by decide +kernel)
theorem orb_76_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 288 384 (by decide +kernel)
theorem orb_76_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 384 480 (by decide +kernel)
theorem orb_76_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 480 576 (by decide +kernel)
theorem orb_76_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 576 672 (by decide +kernel)
theorem orb_76_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 76 = true :=
  VSym.of_range' (f := fun i => d.orb i 76) 672 687 (by decide +kernel)
theorem orb_77_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 0 96 (by decide +kernel)
theorem orb_77_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 96 192 (by decide +kernel)
theorem orb_77_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 192 288 (by decide +kernel)
theorem orb_77_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 288 384 (by decide +kernel)
theorem orb_77_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 384 480 (by decide +kernel)
theorem orb_77_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 480 576 (by decide +kernel)
theorem orb_77_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 576 672 (by decide +kernel)
theorem orb_77_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 77 = true :=
  VSym.of_range' (f := fun i => d.orb i 77) 672 687 (by decide +kernel)
theorem orb_78_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 0 96 (by decide +kernel)
theorem orb_78_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 96 192 (by decide +kernel)
theorem orb_78_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 192 288 (by decide +kernel)
theorem orb_78_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 288 384 (by decide +kernel)
theorem orb_78_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 384 480 (by decide +kernel)
theorem orb_78_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 480 576 (by decide +kernel)
theorem orb_78_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 576 672 (by decide +kernel)
theorem orb_78_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 78 = true :=
  VSym.of_range' (f := fun i => d.orb i 78) 672 687 (by decide +kernel)
theorem orb_79_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 0 96 (by decide +kernel)
theorem orb_79_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 96 192 (by decide +kernel)
theorem orb_79_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 192 288 (by decide +kernel)
theorem orb_79_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 288 384 (by decide +kernel)
theorem orb_79_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 384 480 (by decide +kernel)
theorem orb_79_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 480 576 (by decide +kernel)
theorem orb_79_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 576 672 (by decide +kernel)
theorem orb_79_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 79 = true :=
  VSym.of_range' (f := fun i => d.orb i 79) 672 687 (by decide +kernel)
theorem orb_80_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 0 96 (by decide +kernel)
theorem orb_80_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 96 192 (by decide +kernel)
theorem orb_80_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 192 288 (by decide +kernel)
theorem orb_80_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 288 384 (by decide +kernel)
theorem orb_80_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 384 480 (by decide +kernel)
theorem orb_80_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 480 576 (by decide +kernel)
theorem orb_80_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 576 672 (by decide +kernel)
theorem orb_80_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 80 = true :=
  VSym.of_range' (f := fun i => d.orb i 80) 672 687 (by decide +kernel)
end VSym7
