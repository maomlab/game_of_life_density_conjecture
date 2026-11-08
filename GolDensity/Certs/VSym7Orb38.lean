import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 342..350. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_342_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 0 96 (by decide +kernel)
theorem orb_342_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 96 192 (by decide +kernel)
theorem orb_342_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 192 288 (by decide +kernel)
theorem orb_342_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 288 384 (by decide +kernel)
theorem orb_342_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 384 480 (by decide +kernel)
theorem orb_342_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 480 576 (by decide +kernel)
theorem orb_342_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 576 672 (by decide +kernel)
theorem orb_342_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 342 = true :=
  VSym.of_range' (f := fun i => d.orb i 342) 672 687 (by decide +kernel)
theorem orb_343_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 0 96 (by decide +kernel)
theorem orb_343_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 96 192 (by decide +kernel)
theorem orb_343_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 192 288 (by decide +kernel)
theorem orb_343_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 288 384 (by decide +kernel)
theorem orb_343_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 384 480 (by decide +kernel)
theorem orb_343_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 480 576 (by decide +kernel)
theorem orb_343_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 576 672 (by decide +kernel)
theorem orb_343_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 343 = true :=
  VSym.of_range' (f := fun i => d.orb i 343) 672 687 (by decide +kernel)
theorem orb_344_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 0 96 (by decide +kernel)
theorem orb_344_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 96 192 (by decide +kernel)
theorem orb_344_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 192 288 (by decide +kernel)
theorem orb_344_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 288 384 (by decide +kernel)
theorem orb_344_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 384 480 (by decide +kernel)
theorem orb_344_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 480 576 (by decide +kernel)
theorem orb_344_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 576 672 (by decide +kernel)
theorem orb_344_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 344 = true :=
  VSym.of_range' (f := fun i => d.orb i 344) 672 687 (by decide +kernel)
theorem orb_345_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 0 96 (by decide +kernel)
theorem orb_345_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 96 192 (by decide +kernel)
theorem orb_345_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 192 288 (by decide +kernel)
theorem orb_345_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 288 384 (by decide +kernel)
theorem orb_345_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 384 480 (by decide +kernel)
theorem orb_345_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 480 576 (by decide +kernel)
theorem orb_345_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 576 672 (by decide +kernel)
theorem orb_345_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 345 = true :=
  VSym.of_range' (f := fun i => d.orb i 345) 672 687 (by decide +kernel)
theorem orb_346_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 0 96 (by decide +kernel)
theorem orb_346_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 96 192 (by decide +kernel)
theorem orb_346_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 192 288 (by decide +kernel)
theorem orb_346_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 288 384 (by decide +kernel)
theorem orb_346_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 384 480 (by decide +kernel)
theorem orb_346_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 480 576 (by decide +kernel)
theorem orb_346_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 576 672 (by decide +kernel)
theorem orb_346_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 346 = true :=
  VSym.of_range' (f := fun i => d.orb i 346) 672 687 (by decide +kernel)
theorem orb_347_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 0 96 (by decide +kernel)
theorem orb_347_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 96 192 (by decide +kernel)
theorem orb_347_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 192 288 (by decide +kernel)
theorem orb_347_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 288 384 (by decide +kernel)
theorem orb_347_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 384 480 (by decide +kernel)
theorem orb_347_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 480 576 (by decide +kernel)
theorem orb_347_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 576 672 (by decide +kernel)
theorem orb_347_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 347 = true :=
  VSym.of_range' (f := fun i => d.orb i 347) 672 687 (by decide +kernel)
theorem orb_348_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 0 96 (by decide +kernel)
theorem orb_348_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 96 192 (by decide +kernel)
theorem orb_348_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 192 288 (by decide +kernel)
theorem orb_348_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 288 384 (by decide +kernel)
theorem orb_348_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 384 480 (by decide +kernel)
theorem orb_348_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 480 576 (by decide +kernel)
theorem orb_348_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 576 672 (by decide +kernel)
theorem orb_348_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 348 = true :=
  VSym.of_range' (f := fun i => d.orb i 348) 672 687 (by decide +kernel)
theorem orb_349_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 0 96 (by decide +kernel)
theorem orb_349_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 96 192 (by decide +kernel)
theorem orb_349_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 192 288 (by decide +kernel)
theorem orb_349_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 288 384 (by decide +kernel)
theorem orb_349_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 384 480 (by decide +kernel)
theorem orb_349_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 480 576 (by decide +kernel)
theorem orb_349_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 576 672 (by decide +kernel)
theorem orb_349_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 349 = true :=
  VSym.of_range' (f := fun i => d.orb i 349) 672 687 (by decide +kernel)
theorem orb_350_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 0 96 (by decide +kernel)
theorem orb_350_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 96 192 (by decide +kernel)
theorem orb_350_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 192 288 (by decide +kernel)
theorem orb_350_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 288 384 (by decide +kernel)
theorem orb_350_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 384 480 (by decide +kernel)
theorem orb_350_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 480 576 (by decide +kernel)
theorem orb_350_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 576 672 (by decide +kernel)
theorem orb_350_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 350 = true :=
  VSym.of_range' (f := fun i => d.orb i 350) 672 687 (by decide +kernel)
end VSym7
