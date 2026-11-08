import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 459..467. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_459_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 0 96 (by decide +kernel)
theorem orb_459_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 96 192 (by decide +kernel)
theorem orb_459_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 192 288 (by decide +kernel)
theorem orb_459_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 288 384 (by decide +kernel)
theorem orb_459_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 384 480 (by decide +kernel)
theorem orb_459_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 480 576 (by decide +kernel)
theorem orb_459_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 576 672 (by decide +kernel)
theorem orb_459_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 459 = true :=
  VSym.of_range' (f := fun i => d.orb i 459) 672 687 (by decide +kernel)
theorem orb_460_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 0 96 (by decide +kernel)
theorem orb_460_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 96 192 (by decide +kernel)
theorem orb_460_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 192 288 (by decide +kernel)
theorem orb_460_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 288 384 (by decide +kernel)
theorem orb_460_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 384 480 (by decide +kernel)
theorem orb_460_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 480 576 (by decide +kernel)
theorem orb_460_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 576 672 (by decide +kernel)
theorem orb_460_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 460 = true :=
  VSym.of_range' (f := fun i => d.orb i 460) 672 687 (by decide +kernel)
theorem orb_461_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 0 96 (by decide +kernel)
theorem orb_461_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 96 192 (by decide +kernel)
theorem orb_461_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 192 288 (by decide +kernel)
theorem orb_461_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 288 384 (by decide +kernel)
theorem orb_461_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 384 480 (by decide +kernel)
theorem orb_461_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 480 576 (by decide +kernel)
theorem orb_461_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 576 672 (by decide +kernel)
theorem orb_461_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 461 = true :=
  VSym.of_range' (f := fun i => d.orb i 461) 672 687 (by decide +kernel)
theorem orb_462_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 0 96 (by decide +kernel)
theorem orb_462_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 96 192 (by decide +kernel)
theorem orb_462_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 192 288 (by decide +kernel)
theorem orb_462_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 288 384 (by decide +kernel)
theorem orb_462_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 384 480 (by decide +kernel)
theorem orb_462_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 480 576 (by decide +kernel)
theorem orb_462_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 576 672 (by decide +kernel)
theorem orb_462_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 462 = true :=
  VSym.of_range' (f := fun i => d.orb i 462) 672 687 (by decide +kernel)
theorem orb_463_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 0 96 (by decide +kernel)
theorem orb_463_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 96 192 (by decide +kernel)
theorem orb_463_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 192 288 (by decide +kernel)
theorem orb_463_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 288 384 (by decide +kernel)
theorem orb_463_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 384 480 (by decide +kernel)
theorem orb_463_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 480 576 (by decide +kernel)
theorem orb_463_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 576 672 (by decide +kernel)
theorem orb_463_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 463 = true :=
  VSym.of_range' (f := fun i => d.orb i 463) 672 687 (by decide +kernel)
theorem orb_464_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 0 96 (by decide +kernel)
theorem orb_464_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 96 192 (by decide +kernel)
theorem orb_464_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 192 288 (by decide +kernel)
theorem orb_464_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 288 384 (by decide +kernel)
theorem orb_464_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 384 480 (by decide +kernel)
theorem orb_464_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 480 576 (by decide +kernel)
theorem orb_464_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 576 672 (by decide +kernel)
theorem orb_464_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 464 = true :=
  VSym.of_range' (f := fun i => d.orb i 464) 672 687 (by decide +kernel)
theorem orb_465_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 0 96 (by decide +kernel)
theorem orb_465_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 96 192 (by decide +kernel)
theorem orb_465_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 192 288 (by decide +kernel)
theorem orb_465_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 288 384 (by decide +kernel)
theorem orb_465_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 384 480 (by decide +kernel)
theorem orb_465_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 480 576 (by decide +kernel)
theorem orb_465_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 576 672 (by decide +kernel)
theorem orb_465_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 465 = true :=
  VSym.of_range' (f := fun i => d.orb i 465) 672 687 (by decide +kernel)
theorem orb_466_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 0 96 (by decide +kernel)
theorem orb_466_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 96 192 (by decide +kernel)
theorem orb_466_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 192 288 (by decide +kernel)
theorem orb_466_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 288 384 (by decide +kernel)
theorem orb_466_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 384 480 (by decide +kernel)
theorem orb_466_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 480 576 (by decide +kernel)
theorem orb_466_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 576 672 (by decide +kernel)
theorem orb_466_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 466 = true :=
  VSym.of_range' (f := fun i => d.orb i 466) 672 687 (by decide +kernel)
theorem orb_467_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 0 96 (by decide +kernel)
theorem orb_467_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 96 192 (by decide +kernel)
theorem orb_467_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 192 288 (by decide +kernel)
theorem orb_467_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 288 384 (by decide +kernel)
theorem orb_467_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 384 480 (by decide +kernel)
theorem orb_467_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 480 576 (by decide +kernel)
theorem orb_467_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 576 672 (by decide +kernel)
theorem orb_467_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 467 = true :=
  VSym.of_range' (f := fun i => d.orb i 467) 672 687 (by decide +kernel)
end VSym7
