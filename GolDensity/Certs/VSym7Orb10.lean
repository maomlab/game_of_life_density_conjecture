import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 90..98. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_90_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 0 96 (by decide +kernel)
theorem orb_90_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 96 192 (by decide +kernel)
theorem orb_90_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 192 288 (by decide +kernel)
theorem orb_90_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 288 384 (by decide +kernel)
theorem orb_90_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 384 480 (by decide +kernel)
theorem orb_90_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 480 576 (by decide +kernel)
theorem orb_90_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 576 672 (by decide +kernel)
theorem orb_90_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 90 = true :=
  VSym.of_range' (f := fun i => d.orb i 90) 672 687 (by decide +kernel)
theorem orb_91_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 0 96 (by decide +kernel)
theorem orb_91_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 96 192 (by decide +kernel)
theorem orb_91_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 192 288 (by decide +kernel)
theorem orb_91_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 288 384 (by decide +kernel)
theorem orb_91_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 384 480 (by decide +kernel)
theorem orb_91_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 480 576 (by decide +kernel)
theorem orb_91_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 576 672 (by decide +kernel)
theorem orb_91_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 91 = true :=
  VSym.of_range' (f := fun i => d.orb i 91) 672 687 (by decide +kernel)
theorem orb_92_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 0 96 (by decide +kernel)
theorem orb_92_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 96 192 (by decide +kernel)
theorem orb_92_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 192 288 (by decide +kernel)
theorem orb_92_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 288 384 (by decide +kernel)
theorem orb_92_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 384 480 (by decide +kernel)
theorem orb_92_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 480 576 (by decide +kernel)
theorem orb_92_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 576 672 (by decide +kernel)
theorem orb_92_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 92 = true :=
  VSym.of_range' (f := fun i => d.orb i 92) 672 687 (by decide +kernel)
theorem orb_93_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 0 96 (by decide +kernel)
theorem orb_93_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 96 192 (by decide +kernel)
theorem orb_93_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 192 288 (by decide +kernel)
theorem orb_93_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 288 384 (by decide +kernel)
theorem orb_93_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 384 480 (by decide +kernel)
theorem orb_93_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 480 576 (by decide +kernel)
theorem orb_93_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 576 672 (by decide +kernel)
theorem orb_93_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 93 = true :=
  VSym.of_range' (f := fun i => d.orb i 93) 672 687 (by decide +kernel)
theorem orb_94_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 0 96 (by decide +kernel)
theorem orb_94_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 96 192 (by decide +kernel)
theorem orb_94_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 192 288 (by decide +kernel)
theorem orb_94_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 288 384 (by decide +kernel)
theorem orb_94_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 384 480 (by decide +kernel)
theorem orb_94_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 480 576 (by decide +kernel)
theorem orb_94_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 576 672 (by decide +kernel)
theorem orb_94_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 94 = true :=
  VSym.of_range' (f := fun i => d.orb i 94) 672 687 (by decide +kernel)
theorem orb_95_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 0 96 (by decide +kernel)
theorem orb_95_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 96 192 (by decide +kernel)
theorem orb_95_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 192 288 (by decide +kernel)
theorem orb_95_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 288 384 (by decide +kernel)
theorem orb_95_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 384 480 (by decide +kernel)
theorem orb_95_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 480 576 (by decide +kernel)
theorem orb_95_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 576 672 (by decide +kernel)
theorem orb_95_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 95 = true :=
  VSym.of_range' (f := fun i => d.orb i 95) 672 687 (by decide +kernel)
theorem orb_96_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 0 96 (by decide +kernel)
theorem orb_96_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 96 192 (by decide +kernel)
theorem orb_96_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 192 288 (by decide +kernel)
theorem orb_96_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 288 384 (by decide +kernel)
theorem orb_96_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 384 480 (by decide +kernel)
theorem orb_96_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 480 576 (by decide +kernel)
theorem orb_96_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 576 672 (by decide +kernel)
theorem orb_96_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 96 = true :=
  VSym.of_range' (f := fun i => d.orb i 96) 672 687 (by decide +kernel)
theorem orb_97_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 0 96 (by decide +kernel)
theorem orb_97_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 96 192 (by decide +kernel)
theorem orb_97_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 192 288 (by decide +kernel)
theorem orb_97_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 288 384 (by decide +kernel)
theorem orb_97_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 384 480 (by decide +kernel)
theorem orb_97_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 480 576 (by decide +kernel)
theorem orb_97_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 576 672 (by decide +kernel)
theorem orb_97_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 97 = true :=
  VSym.of_range' (f := fun i => d.orb i 97) 672 687 (by decide +kernel)
theorem orb_98_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 0 96 (by decide +kernel)
theorem orb_98_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 96 192 (by decide +kernel)
theorem orb_98_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 192 288 (by decide +kernel)
theorem orb_98_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 288 384 (by decide +kernel)
theorem orb_98_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 384 480 (by decide +kernel)
theorem orb_98_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 480 576 (by decide +kernel)
theorem orb_98_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 576 672 (by decide +kernel)
theorem orb_98_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 98 = true :=
  VSym.of_range' (f := fun i => d.orb i 98) 672 687 (by decide +kernel)
end VSym7
