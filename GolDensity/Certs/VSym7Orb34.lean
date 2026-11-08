import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 306..314. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_306_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 0 96 (by decide +kernel)
theorem orb_306_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 96 192 (by decide +kernel)
theorem orb_306_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 192 288 (by decide +kernel)
theorem orb_306_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 288 384 (by decide +kernel)
theorem orb_306_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 384 480 (by decide +kernel)
theorem orb_306_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 480 576 (by decide +kernel)
theorem orb_306_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 576 672 (by decide +kernel)
theorem orb_306_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 306 = true :=
  VSym.of_range' (f := fun i => d.orb i 306) 672 687 (by decide +kernel)
theorem orb_307_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 0 96 (by decide +kernel)
theorem orb_307_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 96 192 (by decide +kernel)
theorem orb_307_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 192 288 (by decide +kernel)
theorem orb_307_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 288 384 (by decide +kernel)
theorem orb_307_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 384 480 (by decide +kernel)
theorem orb_307_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 480 576 (by decide +kernel)
theorem orb_307_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 576 672 (by decide +kernel)
theorem orb_307_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 307 = true :=
  VSym.of_range' (f := fun i => d.orb i 307) 672 687 (by decide +kernel)
theorem orb_308_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 0 96 (by decide +kernel)
theorem orb_308_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 96 192 (by decide +kernel)
theorem orb_308_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 192 288 (by decide +kernel)
theorem orb_308_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 288 384 (by decide +kernel)
theorem orb_308_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 384 480 (by decide +kernel)
theorem orb_308_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 480 576 (by decide +kernel)
theorem orb_308_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 576 672 (by decide +kernel)
theorem orb_308_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 308 = true :=
  VSym.of_range' (f := fun i => d.orb i 308) 672 687 (by decide +kernel)
theorem orb_309_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 0 96 (by decide +kernel)
theorem orb_309_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 96 192 (by decide +kernel)
theorem orb_309_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 192 288 (by decide +kernel)
theorem orb_309_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 288 384 (by decide +kernel)
theorem orb_309_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 384 480 (by decide +kernel)
theorem orb_309_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 480 576 (by decide +kernel)
theorem orb_309_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 576 672 (by decide +kernel)
theorem orb_309_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 309 = true :=
  VSym.of_range' (f := fun i => d.orb i 309) 672 687 (by decide +kernel)
theorem orb_310_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 0 96 (by decide +kernel)
theorem orb_310_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 96 192 (by decide +kernel)
theorem orb_310_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 192 288 (by decide +kernel)
theorem orb_310_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 288 384 (by decide +kernel)
theorem orb_310_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 384 480 (by decide +kernel)
theorem orb_310_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 480 576 (by decide +kernel)
theorem orb_310_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 576 672 (by decide +kernel)
theorem orb_310_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 310 = true :=
  VSym.of_range' (f := fun i => d.orb i 310) 672 687 (by decide +kernel)
theorem orb_311_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 0 96 (by decide +kernel)
theorem orb_311_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 96 192 (by decide +kernel)
theorem orb_311_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 192 288 (by decide +kernel)
theorem orb_311_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 288 384 (by decide +kernel)
theorem orb_311_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 384 480 (by decide +kernel)
theorem orb_311_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 480 576 (by decide +kernel)
theorem orb_311_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 576 672 (by decide +kernel)
theorem orb_311_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 311 = true :=
  VSym.of_range' (f := fun i => d.orb i 311) 672 687 (by decide +kernel)
theorem orb_312_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 0 96 (by decide +kernel)
theorem orb_312_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 96 192 (by decide +kernel)
theorem orb_312_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 192 288 (by decide +kernel)
theorem orb_312_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 288 384 (by decide +kernel)
theorem orb_312_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 384 480 (by decide +kernel)
theorem orb_312_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 480 576 (by decide +kernel)
theorem orb_312_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 576 672 (by decide +kernel)
theorem orb_312_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 312 = true :=
  VSym.of_range' (f := fun i => d.orb i 312) 672 687 (by decide +kernel)
theorem orb_313_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 0 96 (by decide +kernel)
theorem orb_313_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 96 192 (by decide +kernel)
theorem orb_313_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 192 288 (by decide +kernel)
theorem orb_313_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 288 384 (by decide +kernel)
theorem orb_313_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 384 480 (by decide +kernel)
theorem orb_313_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 480 576 (by decide +kernel)
theorem orb_313_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 576 672 (by decide +kernel)
theorem orb_313_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 313 = true :=
  VSym.of_range' (f := fun i => d.orb i 313) 672 687 (by decide +kernel)
theorem orb_314_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 0 96 (by decide +kernel)
theorem orb_314_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 96 192 (by decide +kernel)
theorem orb_314_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 192 288 (by decide +kernel)
theorem orb_314_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 288 384 (by decide +kernel)
theorem orb_314_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 384 480 (by decide +kernel)
theorem orb_314_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 480 576 (by decide +kernel)
theorem orb_314_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 576 672 (by decide +kernel)
theorem orb_314_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 314 = true :=
  VSym.of_range' (f := fun i => d.orb i 314) 672 687 (by decide +kernel)
end VSym7
