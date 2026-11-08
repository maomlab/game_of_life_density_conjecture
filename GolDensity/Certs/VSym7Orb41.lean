import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 369..377. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_369_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 0 96 (by decide +kernel)
theorem orb_369_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 96 192 (by decide +kernel)
theorem orb_369_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 192 288 (by decide +kernel)
theorem orb_369_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 288 384 (by decide +kernel)
theorem orb_369_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 384 480 (by decide +kernel)
theorem orb_369_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 480 576 (by decide +kernel)
theorem orb_369_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 576 672 (by decide +kernel)
theorem orb_369_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 369 = true :=
  VSym.of_range' (f := fun i => d.orb i 369) 672 687 (by decide +kernel)
theorem orb_370_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 0 96 (by decide +kernel)
theorem orb_370_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 96 192 (by decide +kernel)
theorem orb_370_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 192 288 (by decide +kernel)
theorem orb_370_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 288 384 (by decide +kernel)
theorem orb_370_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 384 480 (by decide +kernel)
theorem orb_370_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 480 576 (by decide +kernel)
theorem orb_370_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 576 672 (by decide +kernel)
theorem orb_370_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 370 = true :=
  VSym.of_range' (f := fun i => d.orb i 370) 672 687 (by decide +kernel)
theorem orb_371_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 0 96 (by decide +kernel)
theorem orb_371_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 96 192 (by decide +kernel)
theorem orb_371_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 192 288 (by decide +kernel)
theorem orb_371_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 288 384 (by decide +kernel)
theorem orb_371_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 384 480 (by decide +kernel)
theorem orb_371_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 480 576 (by decide +kernel)
theorem orb_371_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 576 672 (by decide +kernel)
theorem orb_371_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 371 = true :=
  VSym.of_range' (f := fun i => d.orb i 371) 672 687 (by decide +kernel)
theorem orb_372_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 0 96 (by decide +kernel)
theorem orb_372_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 96 192 (by decide +kernel)
theorem orb_372_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 192 288 (by decide +kernel)
theorem orb_372_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 288 384 (by decide +kernel)
theorem orb_372_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 384 480 (by decide +kernel)
theorem orb_372_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 480 576 (by decide +kernel)
theorem orb_372_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 576 672 (by decide +kernel)
theorem orb_372_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 372 = true :=
  VSym.of_range' (f := fun i => d.orb i 372) 672 687 (by decide +kernel)
theorem orb_373_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 0 96 (by decide +kernel)
theorem orb_373_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 96 192 (by decide +kernel)
theorem orb_373_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 192 288 (by decide +kernel)
theorem orb_373_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 288 384 (by decide +kernel)
theorem orb_373_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 384 480 (by decide +kernel)
theorem orb_373_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 480 576 (by decide +kernel)
theorem orb_373_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 576 672 (by decide +kernel)
theorem orb_373_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 373 = true :=
  VSym.of_range' (f := fun i => d.orb i 373) 672 687 (by decide +kernel)
theorem orb_374_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 0 96 (by decide +kernel)
theorem orb_374_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 96 192 (by decide +kernel)
theorem orb_374_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 192 288 (by decide +kernel)
theorem orb_374_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 288 384 (by decide +kernel)
theorem orb_374_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 384 480 (by decide +kernel)
theorem orb_374_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 480 576 (by decide +kernel)
theorem orb_374_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 576 672 (by decide +kernel)
theorem orb_374_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 374 = true :=
  VSym.of_range' (f := fun i => d.orb i 374) 672 687 (by decide +kernel)
theorem orb_375_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 0 96 (by decide +kernel)
theorem orb_375_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 96 192 (by decide +kernel)
theorem orb_375_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 192 288 (by decide +kernel)
theorem orb_375_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 288 384 (by decide +kernel)
theorem orb_375_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 384 480 (by decide +kernel)
theorem orb_375_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 480 576 (by decide +kernel)
theorem orb_375_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 576 672 (by decide +kernel)
theorem orb_375_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 375 = true :=
  VSym.of_range' (f := fun i => d.orb i 375) 672 687 (by decide +kernel)
theorem orb_376_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 0 96 (by decide +kernel)
theorem orb_376_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 96 192 (by decide +kernel)
theorem orb_376_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 192 288 (by decide +kernel)
theorem orb_376_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 288 384 (by decide +kernel)
theorem orb_376_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 384 480 (by decide +kernel)
theorem orb_376_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 480 576 (by decide +kernel)
theorem orb_376_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 576 672 (by decide +kernel)
theorem orb_376_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 376 = true :=
  VSym.of_range' (f := fun i => d.orb i 376) 672 687 (by decide +kernel)
theorem orb_377_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 0 96 (by decide +kernel)
theorem orb_377_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 96 192 (by decide +kernel)
theorem orb_377_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 192 288 (by decide +kernel)
theorem orb_377_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 288 384 (by decide +kernel)
theorem orb_377_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 384 480 (by decide +kernel)
theorem orb_377_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 480 576 (by decide +kernel)
theorem orb_377_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 576 672 (by decide +kernel)
theorem orb_377_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 377 = true :=
  VSym.of_range' (f := fun i => d.orb i 377) 672 687 (by decide +kernel)
end VSym7
