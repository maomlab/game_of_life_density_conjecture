import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 297..305. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_297_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 0 96 (by decide +kernel)
theorem orb_297_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 96 192 (by decide +kernel)
theorem orb_297_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 192 288 (by decide +kernel)
theorem orb_297_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 288 384 (by decide +kernel)
theorem orb_297_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 384 480 (by decide +kernel)
theorem orb_297_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 480 576 (by decide +kernel)
theorem orb_297_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 576 672 (by decide +kernel)
theorem orb_297_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 297 = true :=
  VSym.of_range' (f := fun i => d.orb i 297) 672 687 (by decide +kernel)
theorem orb_298_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 0 96 (by decide +kernel)
theorem orb_298_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 96 192 (by decide +kernel)
theorem orb_298_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 192 288 (by decide +kernel)
theorem orb_298_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 288 384 (by decide +kernel)
theorem orb_298_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 384 480 (by decide +kernel)
theorem orb_298_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 480 576 (by decide +kernel)
theorem orb_298_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 576 672 (by decide +kernel)
theorem orb_298_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 298 = true :=
  VSym.of_range' (f := fun i => d.orb i 298) 672 687 (by decide +kernel)
theorem orb_299_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 0 96 (by decide +kernel)
theorem orb_299_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 96 192 (by decide +kernel)
theorem orb_299_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 192 288 (by decide +kernel)
theorem orb_299_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 288 384 (by decide +kernel)
theorem orb_299_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 384 480 (by decide +kernel)
theorem orb_299_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 480 576 (by decide +kernel)
theorem orb_299_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 576 672 (by decide +kernel)
theorem orb_299_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 299 = true :=
  VSym.of_range' (f := fun i => d.orb i 299) 672 687 (by decide +kernel)
theorem orb_300_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 0 96 (by decide +kernel)
theorem orb_300_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 96 192 (by decide +kernel)
theorem orb_300_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 192 288 (by decide +kernel)
theorem orb_300_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 288 384 (by decide +kernel)
theorem orb_300_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 384 480 (by decide +kernel)
theorem orb_300_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 480 576 (by decide +kernel)
theorem orb_300_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 576 672 (by decide +kernel)
theorem orb_300_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 300 = true :=
  VSym.of_range' (f := fun i => d.orb i 300) 672 687 (by decide +kernel)
theorem orb_301_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 0 96 (by decide +kernel)
theorem orb_301_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 96 192 (by decide +kernel)
theorem orb_301_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 192 288 (by decide +kernel)
theorem orb_301_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 288 384 (by decide +kernel)
theorem orb_301_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 384 480 (by decide +kernel)
theorem orb_301_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 480 576 (by decide +kernel)
theorem orb_301_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 576 672 (by decide +kernel)
theorem orb_301_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 301 = true :=
  VSym.of_range' (f := fun i => d.orb i 301) 672 687 (by decide +kernel)
theorem orb_302_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 0 96 (by decide +kernel)
theorem orb_302_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 96 192 (by decide +kernel)
theorem orb_302_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 192 288 (by decide +kernel)
theorem orb_302_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 288 384 (by decide +kernel)
theorem orb_302_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 384 480 (by decide +kernel)
theorem orb_302_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 480 576 (by decide +kernel)
theorem orb_302_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 576 672 (by decide +kernel)
theorem orb_302_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 302 = true :=
  VSym.of_range' (f := fun i => d.orb i 302) 672 687 (by decide +kernel)
theorem orb_303_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 0 96 (by decide +kernel)
theorem orb_303_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 96 192 (by decide +kernel)
theorem orb_303_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 192 288 (by decide +kernel)
theorem orb_303_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 288 384 (by decide +kernel)
theorem orb_303_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 384 480 (by decide +kernel)
theorem orb_303_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 480 576 (by decide +kernel)
theorem orb_303_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 576 672 (by decide +kernel)
theorem orb_303_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 303 = true :=
  VSym.of_range' (f := fun i => d.orb i 303) 672 687 (by decide +kernel)
theorem orb_304_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 0 96 (by decide +kernel)
theorem orb_304_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 96 192 (by decide +kernel)
theorem orb_304_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 192 288 (by decide +kernel)
theorem orb_304_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 288 384 (by decide +kernel)
theorem orb_304_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 384 480 (by decide +kernel)
theorem orb_304_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 480 576 (by decide +kernel)
theorem orb_304_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 576 672 (by decide +kernel)
theorem orb_304_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 304 = true :=
  VSym.of_range' (f := fun i => d.orb i 304) 672 687 (by decide +kernel)
theorem orb_305_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 0 96 (by decide +kernel)
theorem orb_305_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 96 192 (by decide +kernel)
theorem orb_305_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 192 288 (by decide +kernel)
theorem orb_305_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 288 384 (by decide +kernel)
theorem orb_305_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 384 480 (by decide +kernel)
theorem orb_305_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 480 576 (by decide +kernel)
theorem orb_305_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 576 672 (by decide +kernel)
theorem orb_305_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 305 = true :=
  VSym.of_range' (f := fun i => d.orb i 305) 672 687 (by decide +kernel)
end VSym7
