import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 405..413. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_405_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 0 96 (by decide +kernel)
theorem orb_405_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 96 192 (by decide +kernel)
theorem orb_405_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 192 288 (by decide +kernel)
theorem orb_405_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 288 384 (by decide +kernel)
theorem orb_405_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 384 480 (by decide +kernel)
theorem orb_405_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 480 576 (by decide +kernel)
theorem orb_405_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 576 672 (by decide +kernel)
theorem orb_405_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 405 = true :=
  VSym.of_range' (f := fun i => d.orb i 405) 672 687 (by decide +kernel)
theorem orb_406_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 0 96 (by decide +kernel)
theorem orb_406_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 96 192 (by decide +kernel)
theorem orb_406_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 192 288 (by decide +kernel)
theorem orb_406_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 288 384 (by decide +kernel)
theorem orb_406_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 384 480 (by decide +kernel)
theorem orb_406_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 480 576 (by decide +kernel)
theorem orb_406_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 576 672 (by decide +kernel)
theorem orb_406_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 406 = true :=
  VSym.of_range' (f := fun i => d.orb i 406) 672 687 (by decide +kernel)
theorem orb_407_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 0 96 (by decide +kernel)
theorem orb_407_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 96 192 (by decide +kernel)
theorem orb_407_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 192 288 (by decide +kernel)
theorem orb_407_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 288 384 (by decide +kernel)
theorem orb_407_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 384 480 (by decide +kernel)
theorem orb_407_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 480 576 (by decide +kernel)
theorem orb_407_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 576 672 (by decide +kernel)
theorem orb_407_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 407 = true :=
  VSym.of_range' (f := fun i => d.orb i 407) 672 687 (by decide +kernel)
theorem orb_408_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 0 96 (by decide +kernel)
theorem orb_408_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 96 192 (by decide +kernel)
theorem orb_408_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 192 288 (by decide +kernel)
theorem orb_408_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 288 384 (by decide +kernel)
theorem orb_408_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 384 480 (by decide +kernel)
theorem orb_408_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 480 576 (by decide +kernel)
theorem orb_408_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 576 672 (by decide +kernel)
theorem orb_408_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 408 = true :=
  VSym.of_range' (f := fun i => d.orb i 408) 672 687 (by decide +kernel)
theorem orb_409_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 0 96 (by decide +kernel)
theorem orb_409_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 96 192 (by decide +kernel)
theorem orb_409_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 192 288 (by decide +kernel)
theorem orb_409_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 288 384 (by decide +kernel)
theorem orb_409_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 384 480 (by decide +kernel)
theorem orb_409_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 480 576 (by decide +kernel)
theorem orb_409_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 576 672 (by decide +kernel)
theorem orb_409_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 409 = true :=
  VSym.of_range' (f := fun i => d.orb i 409) 672 687 (by decide +kernel)
theorem orb_410_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 0 96 (by decide +kernel)
theorem orb_410_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 96 192 (by decide +kernel)
theorem orb_410_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 192 288 (by decide +kernel)
theorem orb_410_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 288 384 (by decide +kernel)
theorem orb_410_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 384 480 (by decide +kernel)
theorem orb_410_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 480 576 (by decide +kernel)
theorem orb_410_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 576 672 (by decide +kernel)
theorem orb_410_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 410 = true :=
  VSym.of_range' (f := fun i => d.orb i 410) 672 687 (by decide +kernel)
theorem orb_411_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 0 96 (by decide +kernel)
theorem orb_411_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 96 192 (by decide +kernel)
theorem orb_411_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 192 288 (by decide +kernel)
theorem orb_411_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 288 384 (by decide +kernel)
theorem orb_411_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 384 480 (by decide +kernel)
theorem orb_411_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 480 576 (by decide +kernel)
theorem orb_411_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 576 672 (by decide +kernel)
theorem orb_411_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 411 = true :=
  VSym.of_range' (f := fun i => d.orb i 411) 672 687 (by decide +kernel)
theorem orb_412_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 0 96 (by decide +kernel)
theorem orb_412_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 96 192 (by decide +kernel)
theorem orb_412_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 192 288 (by decide +kernel)
theorem orb_412_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 288 384 (by decide +kernel)
theorem orb_412_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 384 480 (by decide +kernel)
theorem orb_412_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 480 576 (by decide +kernel)
theorem orb_412_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 576 672 (by decide +kernel)
theorem orb_412_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 412 = true :=
  VSym.of_range' (f := fun i => d.orb i 412) 672 687 (by decide +kernel)
theorem orb_413_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 0 96 (by decide +kernel)
theorem orb_413_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 96 192 (by decide +kernel)
theorem orb_413_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 192 288 (by decide +kernel)
theorem orb_413_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 288 384 (by decide +kernel)
theorem orb_413_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 384 480 (by decide +kernel)
theorem orb_413_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 480 576 (by decide +kernel)
theorem orb_413_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 576 672 (by decide +kernel)
theorem orb_413_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 413 = true :=
  VSym.of_range' (f := fun i => d.orb i 413) 672 687 (by decide +kernel)
end VSym7
