import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 270..278. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_270_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 0 96 (by decide +kernel)
theorem orb_270_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 96 192 (by decide +kernel)
theorem orb_270_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 192 288 (by decide +kernel)
theorem orb_270_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 288 384 (by decide +kernel)
theorem orb_270_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 384 480 (by decide +kernel)
theorem orb_270_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 480 576 (by decide +kernel)
theorem orb_270_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 576 672 (by decide +kernel)
theorem orb_270_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 270 = true :=
  VSym.of_range' (f := fun i => d.orb i 270) 672 687 (by decide +kernel)
theorem orb_271_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 0 96 (by decide +kernel)
theorem orb_271_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 96 192 (by decide +kernel)
theorem orb_271_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 192 288 (by decide +kernel)
theorem orb_271_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 288 384 (by decide +kernel)
theorem orb_271_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 384 480 (by decide +kernel)
theorem orb_271_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 480 576 (by decide +kernel)
theorem orb_271_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 576 672 (by decide +kernel)
theorem orb_271_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 271 = true :=
  VSym.of_range' (f := fun i => d.orb i 271) 672 687 (by decide +kernel)
theorem orb_272_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 0 96 (by decide +kernel)
theorem orb_272_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 96 192 (by decide +kernel)
theorem orb_272_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 192 288 (by decide +kernel)
theorem orb_272_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 288 384 (by decide +kernel)
theorem orb_272_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 384 480 (by decide +kernel)
theorem orb_272_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 480 576 (by decide +kernel)
theorem orb_272_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 576 672 (by decide +kernel)
theorem orb_272_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 272 = true :=
  VSym.of_range' (f := fun i => d.orb i 272) 672 687 (by decide +kernel)
theorem orb_273_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 0 96 (by decide +kernel)
theorem orb_273_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 96 192 (by decide +kernel)
theorem orb_273_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 192 288 (by decide +kernel)
theorem orb_273_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 288 384 (by decide +kernel)
theorem orb_273_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 384 480 (by decide +kernel)
theorem orb_273_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 480 576 (by decide +kernel)
theorem orb_273_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 576 672 (by decide +kernel)
theorem orb_273_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 273 = true :=
  VSym.of_range' (f := fun i => d.orb i 273) 672 687 (by decide +kernel)
theorem orb_274_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 0 96 (by decide +kernel)
theorem orb_274_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 96 192 (by decide +kernel)
theorem orb_274_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 192 288 (by decide +kernel)
theorem orb_274_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 288 384 (by decide +kernel)
theorem orb_274_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 384 480 (by decide +kernel)
theorem orb_274_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 480 576 (by decide +kernel)
theorem orb_274_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 576 672 (by decide +kernel)
theorem orb_274_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 274 = true :=
  VSym.of_range' (f := fun i => d.orb i 274) 672 687 (by decide +kernel)
theorem orb_275_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 0 96 (by decide +kernel)
theorem orb_275_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 96 192 (by decide +kernel)
theorem orb_275_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 192 288 (by decide +kernel)
theorem orb_275_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 288 384 (by decide +kernel)
theorem orb_275_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 384 480 (by decide +kernel)
theorem orb_275_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 480 576 (by decide +kernel)
theorem orb_275_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 576 672 (by decide +kernel)
theorem orb_275_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 275 = true :=
  VSym.of_range' (f := fun i => d.orb i 275) 672 687 (by decide +kernel)
theorem orb_276_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 0 96 (by decide +kernel)
theorem orb_276_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 96 192 (by decide +kernel)
theorem orb_276_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 192 288 (by decide +kernel)
theorem orb_276_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 288 384 (by decide +kernel)
theorem orb_276_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 384 480 (by decide +kernel)
theorem orb_276_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 480 576 (by decide +kernel)
theorem orb_276_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 576 672 (by decide +kernel)
theorem orb_276_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 276 = true :=
  VSym.of_range' (f := fun i => d.orb i 276) 672 687 (by decide +kernel)
theorem orb_277_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 0 96 (by decide +kernel)
theorem orb_277_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 96 192 (by decide +kernel)
theorem orb_277_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 192 288 (by decide +kernel)
theorem orb_277_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 288 384 (by decide +kernel)
theorem orb_277_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 384 480 (by decide +kernel)
theorem orb_277_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 480 576 (by decide +kernel)
theorem orb_277_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 576 672 (by decide +kernel)
theorem orb_277_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 277 = true :=
  VSym.of_range' (f := fun i => d.orb i 277) 672 687 (by decide +kernel)
theorem orb_278_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 0 96 (by decide +kernel)
theorem orb_278_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 96 192 (by decide +kernel)
theorem orb_278_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 192 288 (by decide +kernel)
theorem orb_278_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 288 384 (by decide +kernel)
theorem orb_278_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 384 480 (by decide +kernel)
theorem orb_278_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 480 576 (by decide +kernel)
theorem orb_278_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 576 672 (by decide +kernel)
theorem orb_278_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 278 = true :=
  VSym.of_range' (f := fun i => d.orb i 278) 672 687 (by decide +kernel)
end VSym7
