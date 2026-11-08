import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 315..323. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_315_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 0 96 (by decide +kernel)
theorem orb_315_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 96 192 (by decide +kernel)
theorem orb_315_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 192 288 (by decide +kernel)
theorem orb_315_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 288 384 (by decide +kernel)
theorem orb_315_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 384 480 (by decide +kernel)
theorem orb_315_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 480 576 (by decide +kernel)
theorem orb_315_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 576 672 (by decide +kernel)
theorem orb_315_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 315 = true :=
  VSym.of_range' (f := fun i => d.orb i 315) 672 687 (by decide +kernel)
theorem orb_316_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 0 96 (by decide +kernel)
theorem orb_316_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 96 192 (by decide +kernel)
theorem orb_316_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 192 288 (by decide +kernel)
theorem orb_316_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 288 384 (by decide +kernel)
theorem orb_316_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 384 480 (by decide +kernel)
theorem orb_316_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 480 576 (by decide +kernel)
theorem orb_316_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 576 672 (by decide +kernel)
theorem orb_316_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 316 = true :=
  VSym.of_range' (f := fun i => d.orb i 316) 672 687 (by decide +kernel)
theorem orb_317_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 0 96 (by decide +kernel)
theorem orb_317_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 96 192 (by decide +kernel)
theorem orb_317_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 192 288 (by decide +kernel)
theorem orb_317_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 288 384 (by decide +kernel)
theorem orb_317_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 384 480 (by decide +kernel)
theorem orb_317_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 480 576 (by decide +kernel)
theorem orb_317_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 576 672 (by decide +kernel)
theorem orb_317_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 317 = true :=
  VSym.of_range' (f := fun i => d.orb i 317) 672 687 (by decide +kernel)
theorem orb_318_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 0 96 (by decide +kernel)
theorem orb_318_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 96 192 (by decide +kernel)
theorem orb_318_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 192 288 (by decide +kernel)
theorem orb_318_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 288 384 (by decide +kernel)
theorem orb_318_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 384 480 (by decide +kernel)
theorem orb_318_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 480 576 (by decide +kernel)
theorem orb_318_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 576 672 (by decide +kernel)
theorem orb_318_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 318 = true :=
  VSym.of_range' (f := fun i => d.orb i 318) 672 687 (by decide +kernel)
theorem orb_319_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 0 96 (by decide +kernel)
theorem orb_319_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 96 192 (by decide +kernel)
theorem orb_319_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 192 288 (by decide +kernel)
theorem orb_319_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 288 384 (by decide +kernel)
theorem orb_319_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 384 480 (by decide +kernel)
theorem orb_319_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 480 576 (by decide +kernel)
theorem orb_319_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 576 672 (by decide +kernel)
theorem orb_319_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 319 = true :=
  VSym.of_range' (f := fun i => d.orb i 319) 672 687 (by decide +kernel)
theorem orb_320_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 0 96 (by decide +kernel)
theorem orb_320_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 96 192 (by decide +kernel)
theorem orb_320_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 192 288 (by decide +kernel)
theorem orb_320_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 288 384 (by decide +kernel)
theorem orb_320_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 384 480 (by decide +kernel)
theorem orb_320_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 480 576 (by decide +kernel)
theorem orb_320_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 576 672 (by decide +kernel)
theorem orb_320_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 320 = true :=
  VSym.of_range' (f := fun i => d.orb i 320) 672 687 (by decide +kernel)
theorem orb_321_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 0 96 (by decide +kernel)
theorem orb_321_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 96 192 (by decide +kernel)
theorem orb_321_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 192 288 (by decide +kernel)
theorem orb_321_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 288 384 (by decide +kernel)
theorem orb_321_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 384 480 (by decide +kernel)
theorem orb_321_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 480 576 (by decide +kernel)
theorem orb_321_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 576 672 (by decide +kernel)
theorem orb_321_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 321 = true :=
  VSym.of_range' (f := fun i => d.orb i 321) 672 687 (by decide +kernel)
theorem orb_322_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 0 96 (by decide +kernel)
theorem orb_322_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 96 192 (by decide +kernel)
theorem orb_322_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 192 288 (by decide +kernel)
theorem orb_322_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 288 384 (by decide +kernel)
theorem orb_322_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 384 480 (by decide +kernel)
theorem orb_322_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 480 576 (by decide +kernel)
theorem orb_322_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 576 672 (by decide +kernel)
theorem orb_322_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 322 = true :=
  VSym.of_range' (f := fun i => d.orb i 322) 672 687 (by decide +kernel)
theorem orb_323_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 0 96 (by decide +kernel)
theorem orb_323_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 96 192 (by decide +kernel)
theorem orb_323_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 192 288 (by decide +kernel)
theorem orb_323_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 288 384 (by decide +kernel)
theorem orb_323_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 384 480 (by decide +kernel)
theorem orb_323_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 480 576 (by decide +kernel)
theorem orb_323_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 576 672 (by decide +kernel)
theorem orb_323_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 323 = true :=
  VSym.of_range' (f := fun i => d.orb i 323) 672 687 (by decide +kernel)
end VSym7
