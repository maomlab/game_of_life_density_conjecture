import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 576..584. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_576_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 0 96 (by decide +kernel)
theorem orb_576_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 96 192 (by decide +kernel)
theorem orb_576_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 192 288 (by decide +kernel)
theorem orb_576_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 288 384 (by decide +kernel)
theorem orb_576_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 384 480 (by decide +kernel)
theorem orb_576_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 480 576 (by decide +kernel)
theorem orb_576_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 576 672 (by decide +kernel)
theorem orb_576_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 576 = true :=
  VSym.of_range' (f := fun i => d.orb i 576) 672 687 (by decide +kernel)
theorem orb_577_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 0 96 (by decide +kernel)
theorem orb_577_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 96 192 (by decide +kernel)
theorem orb_577_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 192 288 (by decide +kernel)
theorem orb_577_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 288 384 (by decide +kernel)
theorem orb_577_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 384 480 (by decide +kernel)
theorem orb_577_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 480 576 (by decide +kernel)
theorem orb_577_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 576 672 (by decide +kernel)
theorem orb_577_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 577 = true :=
  VSym.of_range' (f := fun i => d.orb i 577) 672 687 (by decide +kernel)
theorem orb_578_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 0 96 (by decide +kernel)
theorem orb_578_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 96 192 (by decide +kernel)
theorem orb_578_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 192 288 (by decide +kernel)
theorem orb_578_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 288 384 (by decide +kernel)
theorem orb_578_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 384 480 (by decide +kernel)
theorem orb_578_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 480 576 (by decide +kernel)
theorem orb_578_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 576 672 (by decide +kernel)
theorem orb_578_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 578 = true :=
  VSym.of_range' (f := fun i => d.orb i 578) 672 687 (by decide +kernel)
theorem orb_579_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 0 96 (by decide +kernel)
theorem orb_579_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 96 192 (by decide +kernel)
theorem orb_579_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 192 288 (by decide +kernel)
theorem orb_579_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 288 384 (by decide +kernel)
theorem orb_579_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 384 480 (by decide +kernel)
theorem orb_579_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 480 576 (by decide +kernel)
theorem orb_579_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 576 672 (by decide +kernel)
theorem orb_579_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 579 = true :=
  VSym.of_range' (f := fun i => d.orb i 579) 672 687 (by decide +kernel)
theorem orb_580_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 0 96 (by decide +kernel)
theorem orb_580_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 96 192 (by decide +kernel)
theorem orb_580_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 192 288 (by decide +kernel)
theorem orb_580_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 288 384 (by decide +kernel)
theorem orb_580_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 384 480 (by decide +kernel)
theorem orb_580_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 480 576 (by decide +kernel)
theorem orb_580_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 576 672 (by decide +kernel)
theorem orb_580_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 580 = true :=
  VSym.of_range' (f := fun i => d.orb i 580) 672 687 (by decide +kernel)
theorem orb_581_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 0 96 (by decide +kernel)
theorem orb_581_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 96 192 (by decide +kernel)
theorem orb_581_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 192 288 (by decide +kernel)
theorem orb_581_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 288 384 (by decide +kernel)
theorem orb_581_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 384 480 (by decide +kernel)
theorem orb_581_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 480 576 (by decide +kernel)
theorem orb_581_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 576 672 (by decide +kernel)
theorem orb_581_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 581 = true :=
  VSym.of_range' (f := fun i => d.orb i 581) 672 687 (by decide +kernel)
theorem orb_582_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 0 96 (by decide +kernel)
theorem orb_582_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 96 192 (by decide +kernel)
theorem orb_582_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 192 288 (by decide +kernel)
theorem orb_582_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 288 384 (by decide +kernel)
theorem orb_582_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 384 480 (by decide +kernel)
theorem orb_582_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 480 576 (by decide +kernel)
theorem orb_582_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 576 672 (by decide +kernel)
theorem orb_582_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 582 = true :=
  VSym.of_range' (f := fun i => d.orb i 582) 672 687 (by decide +kernel)
theorem orb_583_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 0 96 (by decide +kernel)
theorem orb_583_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 96 192 (by decide +kernel)
theorem orb_583_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 192 288 (by decide +kernel)
theorem orb_583_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 288 384 (by decide +kernel)
theorem orb_583_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 384 480 (by decide +kernel)
theorem orb_583_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 480 576 (by decide +kernel)
theorem orb_583_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 576 672 (by decide +kernel)
theorem orb_583_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 583 = true :=
  VSym.of_range' (f := fun i => d.orb i 583) 672 687 (by decide +kernel)
theorem orb_584_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 0 96 (by decide +kernel)
theorem orb_584_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 96 192 (by decide +kernel)
theorem orb_584_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 192 288 (by decide +kernel)
theorem orb_584_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 288 384 (by decide +kernel)
theorem orb_584_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 384 480 (by decide +kernel)
theorem orb_584_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 480 576 (by decide +kernel)
theorem orb_584_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 576 672 (by decide +kernel)
theorem orb_584_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 584 = true :=
  VSym.of_range' (f := fun i => d.orb i 584) 672 687 (by decide +kernel)
end VSym7
