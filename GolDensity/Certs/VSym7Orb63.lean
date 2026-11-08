import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 567..575. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_567_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 0 96 (by decide +kernel)
theorem orb_567_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 96 192 (by decide +kernel)
theorem orb_567_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 192 288 (by decide +kernel)
theorem orb_567_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 288 384 (by decide +kernel)
theorem orb_567_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 384 480 (by decide +kernel)
theorem orb_567_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 480 576 (by decide +kernel)
theorem orb_567_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 576 672 (by decide +kernel)
theorem orb_567_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 567 = true :=
  VSym.of_range' (f := fun i => d.orb i 567) 672 687 (by decide +kernel)
theorem orb_568_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 0 96 (by decide +kernel)
theorem orb_568_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 96 192 (by decide +kernel)
theorem orb_568_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 192 288 (by decide +kernel)
theorem orb_568_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 288 384 (by decide +kernel)
theorem orb_568_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 384 480 (by decide +kernel)
theorem orb_568_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 480 576 (by decide +kernel)
theorem orb_568_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 576 672 (by decide +kernel)
theorem orb_568_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 568 = true :=
  VSym.of_range' (f := fun i => d.orb i 568) 672 687 (by decide +kernel)
theorem orb_569_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 0 96 (by decide +kernel)
theorem orb_569_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 96 192 (by decide +kernel)
theorem orb_569_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 192 288 (by decide +kernel)
theorem orb_569_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 288 384 (by decide +kernel)
theorem orb_569_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 384 480 (by decide +kernel)
theorem orb_569_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 480 576 (by decide +kernel)
theorem orb_569_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 576 672 (by decide +kernel)
theorem orb_569_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 569 = true :=
  VSym.of_range' (f := fun i => d.orb i 569) 672 687 (by decide +kernel)
theorem orb_570_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 0 96 (by decide +kernel)
theorem orb_570_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 96 192 (by decide +kernel)
theorem orb_570_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 192 288 (by decide +kernel)
theorem orb_570_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 288 384 (by decide +kernel)
theorem orb_570_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 384 480 (by decide +kernel)
theorem orb_570_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 480 576 (by decide +kernel)
theorem orb_570_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 576 672 (by decide +kernel)
theorem orb_570_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 570 = true :=
  VSym.of_range' (f := fun i => d.orb i 570) 672 687 (by decide +kernel)
theorem orb_571_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 0 96 (by decide +kernel)
theorem orb_571_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 96 192 (by decide +kernel)
theorem orb_571_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 192 288 (by decide +kernel)
theorem orb_571_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 288 384 (by decide +kernel)
theorem orb_571_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 384 480 (by decide +kernel)
theorem orb_571_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 480 576 (by decide +kernel)
theorem orb_571_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 576 672 (by decide +kernel)
theorem orb_571_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 571 = true :=
  VSym.of_range' (f := fun i => d.orb i 571) 672 687 (by decide +kernel)
theorem orb_572_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 0 96 (by decide +kernel)
theorem orb_572_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 96 192 (by decide +kernel)
theorem orb_572_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 192 288 (by decide +kernel)
theorem orb_572_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 288 384 (by decide +kernel)
theorem orb_572_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 384 480 (by decide +kernel)
theorem orb_572_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 480 576 (by decide +kernel)
theorem orb_572_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 576 672 (by decide +kernel)
theorem orb_572_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 572 = true :=
  VSym.of_range' (f := fun i => d.orb i 572) 672 687 (by decide +kernel)
theorem orb_573_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 0 96 (by decide +kernel)
theorem orb_573_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 96 192 (by decide +kernel)
theorem orb_573_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 192 288 (by decide +kernel)
theorem orb_573_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 288 384 (by decide +kernel)
theorem orb_573_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 384 480 (by decide +kernel)
theorem orb_573_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 480 576 (by decide +kernel)
theorem orb_573_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 576 672 (by decide +kernel)
theorem orb_573_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 573 = true :=
  VSym.of_range' (f := fun i => d.orb i 573) 672 687 (by decide +kernel)
theorem orb_574_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 0 96 (by decide +kernel)
theorem orb_574_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 96 192 (by decide +kernel)
theorem orb_574_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 192 288 (by decide +kernel)
theorem orb_574_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 288 384 (by decide +kernel)
theorem orb_574_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 384 480 (by decide +kernel)
theorem orb_574_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 480 576 (by decide +kernel)
theorem orb_574_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 576 672 (by decide +kernel)
theorem orb_574_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 574 = true :=
  VSym.of_range' (f := fun i => d.orb i 574) 672 687 (by decide +kernel)
theorem orb_575_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 0 96 (by decide +kernel)
theorem orb_575_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 96 192 (by decide +kernel)
theorem orb_575_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 192 288 (by decide +kernel)
theorem orb_575_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 288 384 (by decide +kernel)
theorem orb_575_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 384 480 (by decide +kernel)
theorem orb_575_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 480 576 (by decide +kernel)
theorem orb_575_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 576 672 (by decide +kernel)
theorem orb_575_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 575 = true :=
  VSym.of_range' (f := fun i => d.orb i 575) 672 687 (by decide +kernel)
end VSym7
