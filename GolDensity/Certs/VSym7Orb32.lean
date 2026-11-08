import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 288..296. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_288_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 0 96 (by decide +kernel)
theorem orb_288_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 96 192 (by decide +kernel)
theorem orb_288_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 192 288 (by decide +kernel)
theorem orb_288_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 288 384 (by decide +kernel)
theorem orb_288_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 384 480 (by decide +kernel)
theorem orb_288_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 480 576 (by decide +kernel)
theorem orb_288_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 576 672 (by decide +kernel)
theorem orb_288_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 288 = true :=
  VSym.of_range' (f := fun i => d.orb i 288) 672 687 (by decide +kernel)
theorem orb_289_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 0 96 (by decide +kernel)
theorem orb_289_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 96 192 (by decide +kernel)
theorem orb_289_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 192 288 (by decide +kernel)
theorem orb_289_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 288 384 (by decide +kernel)
theorem orb_289_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 384 480 (by decide +kernel)
theorem orb_289_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 480 576 (by decide +kernel)
theorem orb_289_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 576 672 (by decide +kernel)
theorem orb_289_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 289 = true :=
  VSym.of_range' (f := fun i => d.orb i 289) 672 687 (by decide +kernel)
theorem orb_290_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 0 96 (by decide +kernel)
theorem orb_290_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 96 192 (by decide +kernel)
theorem orb_290_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 192 288 (by decide +kernel)
theorem orb_290_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 288 384 (by decide +kernel)
theorem orb_290_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 384 480 (by decide +kernel)
theorem orb_290_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 480 576 (by decide +kernel)
theorem orb_290_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 576 672 (by decide +kernel)
theorem orb_290_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 290 = true :=
  VSym.of_range' (f := fun i => d.orb i 290) 672 687 (by decide +kernel)
theorem orb_291_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 0 96 (by decide +kernel)
theorem orb_291_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 96 192 (by decide +kernel)
theorem orb_291_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 192 288 (by decide +kernel)
theorem orb_291_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 288 384 (by decide +kernel)
theorem orb_291_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 384 480 (by decide +kernel)
theorem orb_291_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 480 576 (by decide +kernel)
theorem orb_291_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 576 672 (by decide +kernel)
theorem orb_291_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 291 = true :=
  VSym.of_range' (f := fun i => d.orb i 291) 672 687 (by decide +kernel)
theorem orb_292_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 0 96 (by decide +kernel)
theorem orb_292_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 96 192 (by decide +kernel)
theorem orb_292_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 192 288 (by decide +kernel)
theorem orb_292_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 288 384 (by decide +kernel)
theorem orb_292_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 384 480 (by decide +kernel)
theorem orb_292_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 480 576 (by decide +kernel)
theorem orb_292_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 576 672 (by decide +kernel)
theorem orb_292_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 292 = true :=
  VSym.of_range' (f := fun i => d.orb i 292) 672 687 (by decide +kernel)
theorem orb_293_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 0 96 (by decide +kernel)
theorem orb_293_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 96 192 (by decide +kernel)
theorem orb_293_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 192 288 (by decide +kernel)
theorem orb_293_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 288 384 (by decide +kernel)
theorem orb_293_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 384 480 (by decide +kernel)
theorem orb_293_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 480 576 (by decide +kernel)
theorem orb_293_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 576 672 (by decide +kernel)
theorem orb_293_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 293 = true :=
  VSym.of_range' (f := fun i => d.orb i 293) 672 687 (by decide +kernel)
theorem orb_294_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 0 96 (by decide +kernel)
theorem orb_294_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 96 192 (by decide +kernel)
theorem orb_294_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 192 288 (by decide +kernel)
theorem orb_294_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 288 384 (by decide +kernel)
theorem orb_294_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 384 480 (by decide +kernel)
theorem orb_294_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 480 576 (by decide +kernel)
theorem orb_294_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 576 672 (by decide +kernel)
theorem orb_294_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 294 = true :=
  VSym.of_range' (f := fun i => d.orb i 294) 672 687 (by decide +kernel)
theorem orb_295_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 0 96 (by decide +kernel)
theorem orb_295_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 96 192 (by decide +kernel)
theorem orb_295_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 192 288 (by decide +kernel)
theorem orb_295_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 288 384 (by decide +kernel)
theorem orb_295_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 384 480 (by decide +kernel)
theorem orb_295_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 480 576 (by decide +kernel)
theorem orb_295_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 576 672 (by decide +kernel)
theorem orb_295_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 295 = true :=
  VSym.of_range' (f := fun i => d.orb i 295) 672 687 (by decide +kernel)
theorem orb_296_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 0 96 (by decide +kernel)
theorem orb_296_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 96 192 (by decide +kernel)
theorem orb_296_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 192 288 (by decide +kernel)
theorem orb_296_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 288 384 (by decide +kernel)
theorem orb_296_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 384 480 (by decide +kernel)
theorem orb_296_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 480 576 (by decide +kernel)
theorem orb_296_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 576 672 (by decide +kernel)
theorem orb_296_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 296 = true :=
  VSym.of_range' (f := fun i => d.orb i 296) 672 687 (by decide +kernel)
end VSym7
