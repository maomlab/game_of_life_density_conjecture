import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 99..107. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_99_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 0 96 (by decide +kernel)
theorem orb_99_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 96 192 (by decide +kernel)
theorem orb_99_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 192 288 (by decide +kernel)
theorem orb_99_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 288 384 (by decide +kernel)
theorem orb_99_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 384 480 (by decide +kernel)
theorem orb_99_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 480 576 (by decide +kernel)
theorem orb_99_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 576 672 (by decide +kernel)
theorem orb_99_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 99 = true :=
  VSym.of_range' (f := fun i => d.orb i 99) 672 687 (by decide +kernel)
theorem orb_100_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 0 96 (by decide +kernel)
theorem orb_100_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 96 192 (by decide +kernel)
theorem orb_100_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 192 288 (by decide +kernel)
theorem orb_100_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 288 384 (by decide +kernel)
theorem orb_100_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 384 480 (by decide +kernel)
theorem orb_100_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 480 576 (by decide +kernel)
theorem orb_100_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 576 672 (by decide +kernel)
theorem orb_100_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 100 = true :=
  VSym.of_range' (f := fun i => d.orb i 100) 672 687 (by decide +kernel)
theorem orb_101_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 0 96 (by decide +kernel)
theorem orb_101_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 96 192 (by decide +kernel)
theorem orb_101_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 192 288 (by decide +kernel)
theorem orb_101_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 288 384 (by decide +kernel)
theorem orb_101_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 384 480 (by decide +kernel)
theorem orb_101_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 480 576 (by decide +kernel)
theorem orb_101_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 576 672 (by decide +kernel)
theorem orb_101_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 101 = true :=
  VSym.of_range' (f := fun i => d.orb i 101) 672 687 (by decide +kernel)
theorem orb_102_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 0 96 (by decide +kernel)
theorem orb_102_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 96 192 (by decide +kernel)
theorem orb_102_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 192 288 (by decide +kernel)
theorem orb_102_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 288 384 (by decide +kernel)
theorem orb_102_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 384 480 (by decide +kernel)
theorem orb_102_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 480 576 (by decide +kernel)
theorem orb_102_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 576 672 (by decide +kernel)
theorem orb_102_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 102 = true :=
  VSym.of_range' (f := fun i => d.orb i 102) 672 687 (by decide +kernel)
theorem orb_103_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 0 96 (by decide +kernel)
theorem orb_103_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 96 192 (by decide +kernel)
theorem orb_103_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 192 288 (by decide +kernel)
theorem orb_103_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 288 384 (by decide +kernel)
theorem orb_103_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 384 480 (by decide +kernel)
theorem orb_103_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 480 576 (by decide +kernel)
theorem orb_103_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 576 672 (by decide +kernel)
theorem orb_103_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 103 = true :=
  VSym.of_range' (f := fun i => d.orb i 103) 672 687 (by decide +kernel)
theorem orb_104_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 0 96 (by decide +kernel)
theorem orb_104_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 96 192 (by decide +kernel)
theorem orb_104_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 192 288 (by decide +kernel)
theorem orb_104_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 288 384 (by decide +kernel)
theorem orb_104_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 384 480 (by decide +kernel)
theorem orb_104_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 480 576 (by decide +kernel)
theorem orb_104_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 576 672 (by decide +kernel)
theorem orb_104_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 104 = true :=
  VSym.of_range' (f := fun i => d.orb i 104) 672 687 (by decide +kernel)
theorem orb_105_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 0 96 (by decide +kernel)
theorem orb_105_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 96 192 (by decide +kernel)
theorem orb_105_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 192 288 (by decide +kernel)
theorem orb_105_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 288 384 (by decide +kernel)
theorem orb_105_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 384 480 (by decide +kernel)
theorem orb_105_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 480 576 (by decide +kernel)
theorem orb_105_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 576 672 (by decide +kernel)
theorem orb_105_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 105 = true :=
  VSym.of_range' (f := fun i => d.orb i 105) 672 687 (by decide +kernel)
theorem orb_106_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 0 96 (by decide +kernel)
theorem orb_106_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 96 192 (by decide +kernel)
theorem orb_106_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 192 288 (by decide +kernel)
theorem orb_106_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 288 384 (by decide +kernel)
theorem orb_106_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 384 480 (by decide +kernel)
theorem orb_106_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 480 576 (by decide +kernel)
theorem orb_106_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 576 672 (by decide +kernel)
theorem orb_106_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 106 = true :=
  VSym.of_range' (f := fun i => d.orb i 106) 672 687 (by decide +kernel)
theorem orb_107_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 0 96 (by decide +kernel)
theorem orb_107_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 96 192 (by decide +kernel)
theorem orb_107_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 192 288 (by decide +kernel)
theorem orb_107_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 288 384 (by decide +kernel)
theorem orb_107_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 384 480 (by decide +kernel)
theorem orb_107_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 480 576 (by decide +kernel)
theorem orb_107_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 576 672 (by decide +kernel)
theorem orb_107_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 107 = true :=
  VSym.of_range' (f := fun i => d.orb i 107) 672 687 (by decide +kernel)
end VSym7
