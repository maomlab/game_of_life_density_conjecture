import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 585..593. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_585_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 0 96 (by decide +kernel)
theorem orb_585_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 96 192 (by decide +kernel)
theorem orb_585_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 192 288 (by decide +kernel)
theorem orb_585_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 288 384 (by decide +kernel)
theorem orb_585_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 384 480 (by decide +kernel)
theorem orb_585_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 480 576 (by decide +kernel)
theorem orb_585_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 576 672 (by decide +kernel)
theorem orb_585_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 585 = true :=
  VSym.of_range' (f := fun i => d.orb i 585) 672 687 (by decide +kernel)
theorem orb_586_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 0 96 (by decide +kernel)
theorem orb_586_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 96 192 (by decide +kernel)
theorem orb_586_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 192 288 (by decide +kernel)
theorem orb_586_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 288 384 (by decide +kernel)
theorem orb_586_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 384 480 (by decide +kernel)
theorem orb_586_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 480 576 (by decide +kernel)
theorem orb_586_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 576 672 (by decide +kernel)
theorem orb_586_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 586 = true :=
  VSym.of_range' (f := fun i => d.orb i 586) 672 687 (by decide +kernel)
theorem orb_587_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 0 96 (by decide +kernel)
theorem orb_587_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 96 192 (by decide +kernel)
theorem orb_587_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 192 288 (by decide +kernel)
theorem orb_587_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 288 384 (by decide +kernel)
theorem orb_587_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 384 480 (by decide +kernel)
theorem orb_587_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 480 576 (by decide +kernel)
theorem orb_587_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 576 672 (by decide +kernel)
theorem orb_587_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 587 = true :=
  VSym.of_range' (f := fun i => d.orb i 587) 672 687 (by decide +kernel)
theorem orb_588_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 0 96 (by decide +kernel)
theorem orb_588_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 96 192 (by decide +kernel)
theorem orb_588_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 192 288 (by decide +kernel)
theorem orb_588_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 288 384 (by decide +kernel)
theorem orb_588_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 384 480 (by decide +kernel)
theorem orb_588_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 480 576 (by decide +kernel)
theorem orb_588_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 576 672 (by decide +kernel)
theorem orb_588_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 588 = true :=
  VSym.of_range' (f := fun i => d.orb i 588) 672 687 (by decide +kernel)
theorem orb_589_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 0 96 (by decide +kernel)
theorem orb_589_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 96 192 (by decide +kernel)
theorem orb_589_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 192 288 (by decide +kernel)
theorem orb_589_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 288 384 (by decide +kernel)
theorem orb_589_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 384 480 (by decide +kernel)
theorem orb_589_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 480 576 (by decide +kernel)
theorem orb_589_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 576 672 (by decide +kernel)
theorem orb_589_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 589 = true :=
  VSym.of_range' (f := fun i => d.orb i 589) 672 687 (by decide +kernel)
theorem orb_590_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 0 96 (by decide +kernel)
theorem orb_590_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 96 192 (by decide +kernel)
theorem orb_590_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 192 288 (by decide +kernel)
theorem orb_590_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 288 384 (by decide +kernel)
theorem orb_590_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 384 480 (by decide +kernel)
theorem orb_590_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 480 576 (by decide +kernel)
theorem orb_590_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 576 672 (by decide +kernel)
theorem orb_590_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 590 = true :=
  VSym.of_range' (f := fun i => d.orb i 590) 672 687 (by decide +kernel)
theorem orb_591_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 0 96 (by decide +kernel)
theorem orb_591_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 96 192 (by decide +kernel)
theorem orb_591_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 192 288 (by decide +kernel)
theorem orb_591_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 288 384 (by decide +kernel)
theorem orb_591_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 384 480 (by decide +kernel)
theorem orb_591_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 480 576 (by decide +kernel)
theorem orb_591_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 576 672 (by decide +kernel)
theorem orb_591_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 591 = true :=
  VSym.of_range' (f := fun i => d.orb i 591) 672 687 (by decide +kernel)
theorem orb_592_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 0 96 (by decide +kernel)
theorem orb_592_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 96 192 (by decide +kernel)
theorem orb_592_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 192 288 (by decide +kernel)
theorem orb_592_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 288 384 (by decide +kernel)
theorem orb_592_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 384 480 (by decide +kernel)
theorem orb_592_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 480 576 (by decide +kernel)
theorem orb_592_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 576 672 (by decide +kernel)
theorem orb_592_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 592 = true :=
  VSym.of_range' (f := fun i => d.orb i 592) 672 687 (by decide +kernel)
theorem orb_593_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 0 96 (by decide +kernel)
theorem orb_593_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 96 192 (by decide +kernel)
theorem orb_593_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 192 288 (by decide +kernel)
theorem orb_593_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 288 384 (by decide +kernel)
theorem orb_593_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 384 480 (by decide +kernel)
theorem orb_593_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 480 576 (by decide +kernel)
theorem orb_593_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 576 672 (by decide +kernel)
theorem orb_593_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 593 = true :=
  VSym.of_range' (f := fun i => d.orb i 593) 672 687 (by decide +kernel)
end VSym7
