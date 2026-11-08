import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 333..341. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_333_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 0 96 (by decide +kernel)
theorem orb_333_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 96 192 (by decide +kernel)
theorem orb_333_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 192 288 (by decide +kernel)
theorem orb_333_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 288 384 (by decide +kernel)
theorem orb_333_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 384 480 (by decide +kernel)
theorem orb_333_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 480 576 (by decide +kernel)
theorem orb_333_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 576 672 (by decide +kernel)
theorem orb_333_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 333 = true :=
  VSym.of_range' (f := fun i => d.orb i 333) 672 687 (by decide +kernel)
theorem orb_334_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 0 96 (by decide +kernel)
theorem orb_334_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 96 192 (by decide +kernel)
theorem orb_334_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 192 288 (by decide +kernel)
theorem orb_334_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 288 384 (by decide +kernel)
theorem orb_334_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 384 480 (by decide +kernel)
theorem orb_334_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 480 576 (by decide +kernel)
theorem orb_334_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 576 672 (by decide +kernel)
theorem orb_334_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 334 = true :=
  VSym.of_range' (f := fun i => d.orb i 334) 672 687 (by decide +kernel)
theorem orb_335_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 0 96 (by decide +kernel)
theorem orb_335_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 96 192 (by decide +kernel)
theorem orb_335_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 192 288 (by decide +kernel)
theorem orb_335_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 288 384 (by decide +kernel)
theorem orb_335_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 384 480 (by decide +kernel)
theorem orb_335_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 480 576 (by decide +kernel)
theorem orb_335_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 576 672 (by decide +kernel)
theorem orb_335_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 335 = true :=
  VSym.of_range' (f := fun i => d.orb i 335) 672 687 (by decide +kernel)
theorem orb_336_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 0 96 (by decide +kernel)
theorem orb_336_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 96 192 (by decide +kernel)
theorem orb_336_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 192 288 (by decide +kernel)
theorem orb_336_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 288 384 (by decide +kernel)
theorem orb_336_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 384 480 (by decide +kernel)
theorem orb_336_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 480 576 (by decide +kernel)
theorem orb_336_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 576 672 (by decide +kernel)
theorem orb_336_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 336 = true :=
  VSym.of_range' (f := fun i => d.orb i 336) 672 687 (by decide +kernel)
theorem orb_337_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 0 96 (by decide +kernel)
theorem orb_337_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 96 192 (by decide +kernel)
theorem orb_337_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 192 288 (by decide +kernel)
theorem orb_337_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 288 384 (by decide +kernel)
theorem orb_337_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 384 480 (by decide +kernel)
theorem orb_337_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 480 576 (by decide +kernel)
theorem orb_337_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 576 672 (by decide +kernel)
theorem orb_337_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 337 = true :=
  VSym.of_range' (f := fun i => d.orb i 337) 672 687 (by decide +kernel)
theorem orb_338_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 0 96 (by decide +kernel)
theorem orb_338_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 96 192 (by decide +kernel)
theorem orb_338_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 192 288 (by decide +kernel)
theorem orb_338_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 288 384 (by decide +kernel)
theorem orb_338_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 384 480 (by decide +kernel)
theorem orb_338_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 480 576 (by decide +kernel)
theorem orb_338_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 576 672 (by decide +kernel)
theorem orb_338_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 338 = true :=
  VSym.of_range' (f := fun i => d.orb i 338) 672 687 (by decide +kernel)
theorem orb_339_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 0 96 (by decide +kernel)
theorem orb_339_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 96 192 (by decide +kernel)
theorem orb_339_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 192 288 (by decide +kernel)
theorem orb_339_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 288 384 (by decide +kernel)
theorem orb_339_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 384 480 (by decide +kernel)
theorem orb_339_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 480 576 (by decide +kernel)
theorem orb_339_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 576 672 (by decide +kernel)
theorem orb_339_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 339 = true :=
  VSym.of_range' (f := fun i => d.orb i 339) 672 687 (by decide +kernel)
theorem orb_340_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 0 96 (by decide +kernel)
theorem orb_340_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 96 192 (by decide +kernel)
theorem orb_340_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 192 288 (by decide +kernel)
theorem orb_340_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 288 384 (by decide +kernel)
theorem orb_340_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 384 480 (by decide +kernel)
theorem orb_340_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 480 576 (by decide +kernel)
theorem orb_340_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 576 672 (by decide +kernel)
theorem orb_340_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 340 = true :=
  VSym.of_range' (f := fun i => d.orb i 340) 672 687 (by decide +kernel)
theorem orb_341_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 0 96 (by decide +kernel)
theorem orb_341_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 96 192 (by decide +kernel)
theorem orb_341_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 192 288 (by decide +kernel)
theorem orb_341_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 288 384 (by decide +kernel)
theorem orb_341_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 384 480 (by decide +kernel)
theorem orb_341_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 480 576 (by decide +kernel)
theorem orb_341_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 576 672 (by decide +kernel)
theorem orb_341_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 341 = true :=
  VSym.of_range' (f := fun i => d.orb i 341) 672 687 (by decide +kernel)
end VSym7
