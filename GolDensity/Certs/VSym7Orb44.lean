import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 396..404. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_396_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 0 96 (by decide +kernel)
theorem orb_396_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 96 192 (by decide +kernel)
theorem orb_396_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 192 288 (by decide +kernel)
theorem orb_396_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 288 384 (by decide +kernel)
theorem orb_396_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 384 480 (by decide +kernel)
theorem orb_396_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 480 576 (by decide +kernel)
theorem orb_396_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 576 672 (by decide +kernel)
theorem orb_396_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 396 = true :=
  VSym.of_range' (f := fun i => d.orb i 396) 672 687 (by decide +kernel)
theorem orb_397_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 0 96 (by decide +kernel)
theorem orb_397_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 96 192 (by decide +kernel)
theorem orb_397_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 192 288 (by decide +kernel)
theorem orb_397_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 288 384 (by decide +kernel)
theorem orb_397_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 384 480 (by decide +kernel)
theorem orb_397_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 480 576 (by decide +kernel)
theorem orb_397_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 576 672 (by decide +kernel)
theorem orb_397_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 397 = true :=
  VSym.of_range' (f := fun i => d.orb i 397) 672 687 (by decide +kernel)
theorem orb_398_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 0 96 (by decide +kernel)
theorem orb_398_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 96 192 (by decide +kernel)
theorem orb_398_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 192 288 (by decide +kernel)
theorem orb_398_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 288 384 (by decide +kernel)
theorem orb_398_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 384 480 (by decide +kernel)
theorem orb_398_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 480 576 (by decide +kernel)
theorem orb_398_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 576 672 (by decide +kernel)
theorem orb_398_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 398 = true :=
  VSym.of_range' (f := fun i => d.orb i 398) 672 687 (by decide +kernel)
theorem orb_399_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 0 96 (by decide +kernel)
theorem orb_399_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 96 192 (by decide +kernel)
theorem orb_399_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 192 288 (by decide +kernel)
theorem orb_399_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 288 384 (by decide +kernel)
theorem orb_399_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 384 480 (by decide +kernel)
theorem orb_399_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 480 576 (by decide +kernel)
theorem orb_399_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 576 672 (by decide +kernel)
theorem orb_399_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 399 = true :=
  VSym.of_range' (f := fun i => d.orb i 399) 672 687 (by decide +kernel)
theorem orb_400_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 0 96 (by decide +kernel)
theorem orb_400_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 96 192 (by decide +kernel)
theorem orb_400_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 192 288 (by decide +kernel)
theorem orb_400_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 288 384 (by decide +kernel)
theorem orb_400_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 384 480 (by decide +kernel)
theorem orb_400_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 480 576 (by decide +kernel)
theorem orb_400_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 576 672 (by decide +kernel)
theorem orb_400_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 400 = true :=
  VSym.of_range' (f := fun i => d.orb i 400) 672 687 (by decide +kernel)
theorem orb_401_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 0 96 (by decide +kernel)
theorem orb_401_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 96 192 (by decide +kernel)
theorem orb_401_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 192 288 (by decide +kernel)
theorem orb_401_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 288 384 (by decide +kernel)
theorem orb_401_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 384 480 (by decide +kernel)
theorem orb_401_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 480 576 (by decide +kernel)
theorem orb_401_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 576 672 (by decide +kernel)
theorem orb_401_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 401 = true :=
  VSym.of_range' (f := fun i => d.orb i 401) 672 687 (by decide +kernel)
theorem orb_402_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 0 96 (by decide +kernel)
theorem orb_402_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 96 192 (by decide +kernel)
theorem orb_402_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 192 288 (by decide +kernel)
theorem orb_402_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 288 384 (by decide +kernel)
theorem orb_402_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 384 480 (by decide +kernel)
theorem orb_402_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 480 576 (by decide +kernel)
theorem orb_402_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 576 672 (by decide +kernel)
theorem orb_402_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 402 = true :=
  VSym.of_range' (f := fun i => d.orb i 402) 672 687 (by decide +kernel)
theorem orb_403_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 0 96 (by decide +kernel)
theorem orb_403_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 96 192 (by decide +kernel)
theorem orb_403_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 192 288 (by decide +kernel)
theorem orb_403_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 288 384 (by decide +kernel)
theorem orb_403_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 384 480 (by decide +kernel)
theorem orb_403_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 480 576 (by decide +kernel)
theorem orb_403_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 576 672 (by decide +kernel)
theorem orb_403_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 403 = true :=
  VSym.of_range' (f := fun i => d.orb i 403) 672 687 (by decide +kernel)
theorem orb_404_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 0 96 (by decide +kernel)
theorem orb_404_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 96 192 (by decide +kernel)
theorem orb_404_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 192 288 (by decide +kernel)
theorem orb_404_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 288 384 (by decide +kernel)
theorem orb_404_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 384 480 (by decide +kernel)
theorem orb_404_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 480 576 (by decide +kernel)
theorem orb_404_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 576 672 (by decide +kernel)
theorem orb_404_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 404 = true :=
  VSym.of_range' (f := fun i => d.orb i 404) 672 687 (by decide +kernel)
end VSym7
