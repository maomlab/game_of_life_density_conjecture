import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 531..539. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_531_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 0 96 (by decide +kernel)
theorem orb_531_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 96 192 (by decide +kernel)
theorem orb_531_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 192 288 (by decide +kernel)
theorem orb_531_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 288 384 (by decide +kernel)
theorem orb_531_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 384 480 (by decide +kernel)
theorem orb_531_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 480 576 (by decide +kernel)
theorem orb_531_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 576 672 (by decide +kernel)
theorem orb_531_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 531 = true :=
  VSym.of_range' (f := fun i => d.orb i 531) 672 687 (by decide +kernel)
theorem orb_532_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 0 96 (by decide +kernel)
theorem orb_532_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 96 192 (by decide +kernel)
theorem orb_532_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 192 288 (by decide +kernel)
theorem orb_532_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 288 384 (by decide +kernel)
theorem orb_532_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 384 480 (by decide +kernel)
theorem orb_532_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 480 576 (by decide +kernel)
theorem orb_532_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 576 672 (by decide +kernel)
theorem orb_532_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 532 = true :=
  VSym.of_range' (f := fun i => d.orb i 532) 672 687 (by decide +kernel)
theorem orb_533_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 0 96 (by decide +kernel)
theorem orb_533_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 96 192 (by decide +kernel)
theorem orb_533_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 192 288 (by decide +kernel)
theorem orb_533_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 288 384 (by decide +kernel)
theorem orb_533_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 384 480 (by decide +kernel)
theorem orb_533_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 480 576 (by decide +kernel)
theorem orb_533_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 576 672 (by decide +kernel)
theorem orb_533_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 533 = true :=
  VSym.of_range' (f := fun i => d.orb i 533) 672 687 (by decide +kernel)
theorem orb_534_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 0 96 (by decide +kernel)
theorem orb_534_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 96 192 (by decide +kernel)
theorem orb_534_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 192 288 (by decide +kernel)
theorem orb_534_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 288 384 (by decide +kernel)
theorem orb_534_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 384 480 (by decide +kernel)
theorem orb_534_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 480 576 (by decide +kernel)
theorem orb_534_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 576 672 (by decide +kernel)
theorem orb_534_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 534 = true :=
  VSym.of_range' (f := fun i => d.orb i 534) 672 687 (by decide +kernel)
theorem orb_535_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 0 96 (by decide +kernel)
theorem orb_535_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 96 192 (by decide +kernel)
theorem orb_535_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 192 288 (by decide +kernel)
theorem orb_535_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 288 384 (by decide +kernel)
theorem orb_535_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 384 480 (by decide +kernel)
theorem orb_535_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 480 576 (by decide +kernel)
theorem orb_535_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 576 672 (by decide +kernel)
theorem orb_535_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 535 = true :=
  VSym.of_range' (f := fun i => d.orb i 535) 672 687 (by decide +kernel)
theorem orb_536_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 0 96 (by decide +kernel)
theorem orb_536_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 96 192 (by decide +kernel)
theorem orb_536_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 192 288 (by decide +kernel)
theorem orb_536_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 288 384 (by decide +kernel)
theorem orb_536_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 384 480 (by decide +kernel)
theorem orb_536_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 480 576 (by decide +kernel)
theorem orb_536_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 576 672 (by decide +kernel)
theorem orb_536_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 536 = true :=
  VSym.of_range' (f := fun i => d.orb i 536) 672 687 (by decide +kernel)
theorem orb_537_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 0 96 (by decide +kernel)
theorem orb_537_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 96 192 (by decide +kernel)
theorem orb_537_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 192 288 (by decide +kernel)
theorem orb_537_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 288 384 (by decide +kernel)
theorem orb_537_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 384 480 (by decide +kernel)
theorem orb_537_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 480 576 (by decide +kernel)
theorem orb_537_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 576 672 (by decide +kernel)
theorem orb_537_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 537 = true :=
  VSym.of_range' (f := fun i => d.orb i 537) 672 687 (by decide +kernel)
theorem orb_538_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 0 96 (by decide +kernel)
theorem orb_538_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 96 192 (by decide +kernel)
theorem orb_538_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 192 288 (by decide +kernel)
theorem orb_538_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 288 384 (by decide +kernel)
theorem orb_538_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 384 480 (by decide +kernel)
theorem orb_538_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 480 576 (by decide +kernel)
theorem orb_538_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 576 672 (by decide +kernel)
theorem orb_538_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 538 = true :=
  VSym.of_range' (f := fun i => d.orb i 538) 672 687 (by decide +kernel)
theorem orb_539_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 0 96 (by decide +kernel)
theorem orb_539_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 96 192 (by decide +kernel)
theorem orb_539_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 192 288 (by decide +kernel)
theorem orb_539_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 288 384 (by decide +kernel)
theorem orb_539_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 384 480 (by decide +kernel)
theorem orb_539_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 480 576 (by decide +kernel)
theorem orb_539_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 576 672 (by decide +kernel)
theorem orb_539_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 539 = true :=
  VSym.of_range' (f := fun i => d.orb i 539) 672 687 (by decide +kernel)
end VSym7
