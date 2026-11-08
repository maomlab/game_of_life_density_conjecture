import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 378..386. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_378_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 0 96 (by decide +kernel)
theorem orb_378_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 96 192 (by decide +kernel)
theorem orb_378_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 192 288 (by decide +kernel)
theorem orb_378_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 288 384 (by decide +kernel)
theorem orb_378_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 384 480 (by decide +kernel)
theorem orb_378_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 480 576 (by decide +kernel)
theorem orb_378_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 576 672 (by decide +kernel)
theorem orb_378_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 378 = true :=
  VSym.of_range' (f := fun i => d.orb i 378) 672 687 (by decide +kernel)
theorem orb_379_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 0 96 (by decide +kernel)
theorem orb_379_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 96 192 (by decide +kernel)
theorem orb_379_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 192 288 (by decide +kernel)
theorem orb_379_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 288 384 (by decide +kernel)
theorem orb_379_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 384 480 (by decide +kernel)
theorem orb_379_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 480 576 (by decide +kernel)
theorem orb_379_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 576 672 (by decide +kernel)
theorem orb_379_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 379 = true :=
  VSym.of_range' (f := fun i => d.orb i 379) 672 687 (by decide +kernel)
theorem orb_380_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 0 96 (by decide +kernel)
theorem orb_380_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 96 192 (by decide +kernel)
theorem orb_380_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 192 288 (by decide +kernel)
theorem orb_380_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 288 384 (by decide +kernel)
theorem orb_380_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 384 480 (by decide +kernel)
theorem orb_380_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 480 576 (by decide +kernel)
theorem orb_380_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 576 672 (by decide +kernel)
theorem orb_380_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 380 = true :=
  VSym.of_range' (f := fun i => d.orb i 380) 672 687 (by decide +kernel)
theorem orb_381_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 0 96 (by decide +kernel)
theorem orb_381_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 96 192 (by decide +kernel)
theorem orb_381_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 192 288 (by decide +kernel)
theorem orb_381_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 288 384 (by decide +kernel)
theorem orb_381_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 384 480 (by decide +kernel)
theorem orb_381_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 480 576 (by decide +kernel)
theorem orb_381_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 576 672 (by decide +kernel)
theorem orb_381_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 381 = true :=
  VSym.of_range' (f := fun i => d.orb i 381) 672 687 (by decide +kernel)
theorem orb_382_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 0 96 (by decide +kernel)
theorem orb_382_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 96 192 (by decide +kernel)
theorem orb_382_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 192 288 (by decide +kernel)
theorem orb_382_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 288 384 (by decide +kernel)
theorem orb_382_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 384 480 (by decide +kernel)
theorem orb_382_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 480 576 (by decide +kernel)
theorem orb_382_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 576 672 (by decide +kernel)
theorem orb_382_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 382 = true :=
  VSym.of_range' (f := fun i => d.orb i 382) 672 687 (by decide +kernel)
theorem orb_383_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 0 96 (by decide +kernel)
theorem orb_383_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 96 192 (by decide +kernel)
theorem orb_383_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 192 288 (by decide +kernel)
theorem orb_383_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 288 384 (by decide +kernel)
theorem orb_383_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 384 480 (by decide +kernel)
theorem orb_383_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 480 576 (by decide +kernel)
theorem orb_383_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 576 672 (by decide +kernel)
theorem orb_383_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 383 = true :=
  VSym.of_range' (f := fun i => d.orb i 383) 672 687 (by decide +kernel)
theorem orb_384_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 0 96 (by decide +kernel)
theorem orb_384_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 96 192 (by decide +kernel)
theorem orb_384_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 192 288 (by decide +kernel)
theorem orb_384_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 288 384 (by decide +kernel)
theorem orb_384_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 384 480 (by decide +kernel)
theorem orb_384_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 480 576 (by decide +kernel)
theorem orb_384_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 576 672 (by decide +kernel)
theorem orb_384_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 384 = true :=
  VSym.of_range' (f := fun i => d.orb i 384) 672 687 (by decide +kernel)
theorem orb_385_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 0 96 (by decide +kernel)
theorem orb_385_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 96 192 (by decide +kernel)
theorem orb_385_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 192 288 (by decide +kernel)
theorem orb_385_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 288 384 (by decide +kernel)
theorem orb_385_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 384 480 (by decide +kernel)
theorem orb_385_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 480 576 (by decide +kernel)
theorem orb_385_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 576 672 (by decide +kernel)
theorem orb_385_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 385 = true :=
  VSym.of_range' (f := fun i => d.orb i 385) 672 687 (by decide +kernel)
theorem orb_386_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 0 96 (by decide +kernel)
theorem orb_386_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 96 192 (by decide +kernel)
theorem orb_386_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 192 288 (by decide +kernel)
theorem orb_386_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 288 384 (by decide +kernel)
theorem orb_386_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 384 480 (by decide +kernel)
theorem orb_386_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 480 576 (by decide +kernel)
theorem orb_386_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 576 672 (by decide +kernel)
theorem orb_386_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 386 = true :=
  VSym.of_range' (f := fun i => d.orb i 386) 672 687 (by decide +kernel)
end VSym7
