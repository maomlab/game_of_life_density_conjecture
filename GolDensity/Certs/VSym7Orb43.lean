import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 387..395. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_387_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 0 96 (by decide +kernel)
theorem orb_387_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 96 192 (by decide +kernel)
theorem orb_387_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 192 288 (by decide +kernel)
theorem orb_387_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 288 384 (by decide +kernel)
theorem orb_387_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 384 480 (by decide +kernel)
theorem orb_387_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 480 576 (by decide +kernel)
theorem orb_387_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 576 672 (by decide +kernel)
theorem orb_387_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 387 = true :=
  VSym.of_range' (f := fun i => d.orb i 387) 672 687 (by decide +kernel)
theorem orb_388_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 0 96 (by decide +kernel)
theorem orb_388_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 96 192 (by decide +kernel)
theorem orb_388_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 192 288 (by decide +kernel)
theorem orb_388_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 288 384 (by decide +kernel)
theorem orb_388_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 384 480 (by decide +kernel)
theorem orb_388_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 480 576 (by decide +kernel)
theorem orb_388_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 576 672 (by decide +kernel)
theorem orb_388_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 388 = true :=
  VSym.of_range' (f := fun i => d.orb i 388) 672 687 (by decide +kernel)
theorem orb_389_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 0 96 (by decide +kernel)
theorem orb_389_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 96 192 (by decide +kernel)
theorem orb_389_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 192 288 (by decide +kernel)
theorem orb_389_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 288 384 (by decide +kernel)
theorem orb_389_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 384 480 (by decide +kernel)
theorem orb_389_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 480 576 (by decide +kernel)
theorem orb_389_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 576 672 (by decide +kernel)
theorem orb_389_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 389 = true :=
  VSym.of_range' (f := fun i => d.orb i 389) 672 687 (by decide +kernel)
theorem orb_390_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 0 96 (by decide +kernel)
theorem orb_390_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 96 192 (by decide +kernel)
theorem orb_390_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 192 288 (by decide +kernel)
theorem orb_390_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 288 384 (by decide +kernel)
theorem orb_390_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 384 480 (by decide +kernel)
theorem orb_390_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 480 576 (by decide +kernel)
theorem orb_390_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 576 672 (by decide +kernel)
theorem orb_390_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 390 = true :=
  VSym.of_range' (f := fun i => d.orb i 390) 672 687 (by decide +kernel)
theorem orb_391_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 0 96 (by decide +kernel)
theorem orb_391_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 96 192 (by decide +kernel)
theorem orb_391_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 192 288 (by decide +kernel)
theorem orb_391_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 288 384 (by decide +kernel)
theorem orb_391_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 384 480 (by decide +kernel)
theorem orb_391_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 480 576 (by decide +kernel)
theorem orb_391_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 576 672 (by decide +kernel)
theorem orb_391_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 391 = true :=
  VSym.of_range' (f := fun i => d.orb i 391) 672 687 (by decide +kernel)
theorem orb_392_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 0 96 (by decide +kernel)
theorem orb_392_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 96 192 (by decide +kernel)
theorem orb_392_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 192 288 (by decide +kernel)
theorem orb_392_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 288 384 (by decide +kernel)
theorem orb_392_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 384 480 (by decide +kernel)
theorem orb_392_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 480 576 (by decide +kernel)
theorem orb_392_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 576 672 (by decide +kernel)
theorem orb_392_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 392 = true :=
  VSym.of_range' (f := fun i => d.orb i 392) 672 687 (by decide +kernel)
theorem orb_393_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 0 96 (by decide +kernel)
theorem orb_393_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 96 192 (by decide +kernel)
theorem orb_393_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 192 288 (by decide +kernel)
theorem orb_393_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 288 384 (by decide +kernel)
theorem orb_393_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 384 480 (by decide +kernel)
theorem orb_393_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 480 576 (by decide +kernel)
theorem orb_393_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 576 672 (by decide +kernel)
theorem orb_393_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 393 = true :=
  VSym.of_range' (f := fun i => d.orb i 393) 672 687 (by decide +kernel)
theorem orb_394_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 0 96 (by decide +kernel)
theorem orb_394_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 96 192 (by decide +kernel)
theorem orb_394_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 192 288 (by decide +kernel)
theorem orb_394_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 288 384 (by decide +kernel)
theorem orb_394_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 384 480 (by decide +kernel)
theorem orb_394_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 480 576 (by decide +kernel)
theorem orb_394_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 576 672 (by decide +kernel)
theorem orb_394_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 394 = true :=
  VSym.of_range' (f := fun i => d.orb i 394) 672 687 (by decide +kernel)
theorem orb_395_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 0 96 (by decide +kernel)
theorem orb_395_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 96 192 (by decide +kernel)
theorem orb_395_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 192 288 (by decide +kernel)
theorem orb_395_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 288 384 (by decide +kernel)
theorem orb_395_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 384 480 (by decide +kernel)
theorem orb_395_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 480 576 (by decide +kernel)
theorem orb_395_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 576 672 (by decide +kernel)
theorem orb_395_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 395 = true :=
  VSym.of_range' (f := fun i => d.orb i 395) 672 687 (by decide +kernel)
end VSym7
