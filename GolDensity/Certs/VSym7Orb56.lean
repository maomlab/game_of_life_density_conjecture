import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 504..512. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_504_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 0 96 (by decide +kernel)
theorem orb_504_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 96 192 (by decide +kernel)
theorem orb_504_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 192 288 (by decide +kernel)
theorem orb_504_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 288 384 (by decide +kernel)
theorem orb_504_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 384 480 (by decide +kernel)
theorem orb_504_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 480 576 (by decide +kernel)
theorem orb_504_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 576 672 (by decide +kernel)
theorem orb_504_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 504 = true :=
  VSym.of_range' (f := fun i => d.orb i 504) 672 687 (by decide +kernel)
theorem orb_505_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 0 96 (by decide +kernel)
theorem orb_505_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 96 192 (by decide +kernel)
theorem orb_505_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 192 288 (by decide +kernel)
theorem orb_505_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 288 384 (by decide +kernel)
theorem orb_505_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 384 480 (by decide +kernel)
theorem orb_505_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 480 576 (by decide +kernel)
theorem orb_505_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 576 672 (by decide +kernel)
theorem orb_505_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 505 = true :=
  VSym.of_range' (f := fun i => d.orb i 505) 672 687 (by decide +kernel)
theorem orb_506_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 0 96 (by decide +kernel)
theorem orb_506_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 96 192 (by decide +kernel)
theorem orb_506_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 192 288 (by decide +kernel)
theorem orb_506_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 288 384 (by decide +kernel)
theorem orb_506_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 384 480 (by decide +kernel)
theorem orb_506_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 480 576 (by decide +kernel)
theorem orb_506_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 576 672 (by decide +kernel)
theorem orb_506_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 506 = true :=
  VSym.of_range' (f := fun i => d.orb i 506) 672 687 (by decide +kernel)
theorem orb_507_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 0 96 (by decide +kernel)
theorem orb_507_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 96 192 (by decide +kernel)
theorem orb_507_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 192 288 (by decide +kernel)
theorem orb_507_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 288 384 (by decide +kernel)
theorem orb_507_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 384 480 (by decide +kernel)
theorem orb_507_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 480 576 (by decide +kernel)
theorem orb_507_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 576 672 (by decide +kernel)
theorem orb_507_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 507 = true :=
  VSym.of_range' (f := fun i => d.orb i 507) 672 687 (by decide +kernel)
theorem orb_508_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 0 96 (by decide +kernel)
theorem orb_508_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 96 192 (by decide +kernel)
theorem orb_508_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 192 288 (by decide +kernel)
theorem orb_508_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 288 384 (by decide +kernel)
theorem orb_508_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 384 480 (by decide +kernel)
theorem orb_508_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 480 576 (by decide +kernel)
theorem orb_508_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 576 672 (by decide +kernel)
theorem orb_508_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 508 = true :=
  VSym.of_range' (f := fun i => d.orb i 508) 672 687 (by decide +kernel)
theorem orb_509_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 0 96 (by decide +kernel)
theorem orb_509_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 96 192 (by decide +kernel)
theorem orb_509_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 192 288 (by decide +kernel)
theorem orb_509_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 288 384 (by decide +kernel)
theorem orb_509_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 384 480 (by decide +kernel)
theorem orb_509_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 480 576 (by decide +kernel)
theorem orb_509_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 576 672 (by decide +kernel)
theorem orb_509_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 509 = true :=
  VSym.of_range' (f := fun i => d.orb i 509) 672 687 (by decide +kernel)
theorem orb_510_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 0 96 (by decide +kernel)
theorem orb_510_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 96 192 (by decide +kernel)
theorem orb_510_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 192 288 (by decide +kernel)
theorem orb_510_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 288 384 (by decide +kernel)
theorem orb_510_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 384 480 (by decide +kernel)
theorem orb_510_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 480 576 (by decide +kernel)
theorem orb_510_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 576 672 (by decide +kernel)
theorem orb_510_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 510 = true :=
  VSym.of_range' (f := fun i => d.orb i 510) 672 687 (by decide +kernel)
theorem orb_511_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 0 96 (by decide +kernel)
theorem orb_511_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 96 192 (by decide +kernel)
theorem orb_511_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 192 288 (by decide +kernel)
theorem orb_511_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 288 384 (by decide +kernel)
theorem orb_511_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 384 480 (by decide +kernel)
theorem orb_511_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 480 576 (by decide +kernel)
theorem orb_511_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 576 672 (by decide +kernel)
theorem orb_511_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 511 = true :=
  VSym.of_range' (f := fun i => d.orb i 511) 672 687 (by decide +kernel)
theorem orb_512_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 0 96 (by decide +kernel)
theorem orb_512_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 96 192 (by decide +kernel)
theorem orb_512_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 192 288 (by decide +kernel)
theorem orb_512_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 288 384 (by decide +kernel)
theorem orb_512_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 384 480 (by decide +kernel)
theorem orb_512_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 480 576 (by decide +kernel)
theorem orb_512_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 576 672 (by decide +kernel)
theorem orb_512_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 512 = true :=
  VSym.of_range' (f := fun i => d.orb i 512) 672 687 (by decide +kernel)
end VSym7
