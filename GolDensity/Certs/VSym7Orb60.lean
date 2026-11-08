import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 540..548. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_540_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 0 96 (by decide +kernel)
theorem orb_540_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 96 192 (by decide +kernel)
theorem orb_540_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 192 288 (by decide +kernel)
theorem orb_540_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 288 384 (by decide +kernel)
theorem orb_540_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 384 480 (by decide +kernel)
theorem orb_540_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 480 576 (by decide +kernel)
theorem orb_540_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 576 672 (by decide +kernel)
theorem orb_540_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 540 = true :=
  VSym.of_range' (f := fun i => d.orb i 540) 672 687 (by decide +kernel)
theorem orb_541_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 0 96 (by decide +kernel)
theorem orb_541_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 96 192 (by decide +kernel)
theorem orb_541_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 192 288 (by decide +kernel)
theorem orb_541_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 288 384 (by decide +kernel)
theorem orb_541_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 384 480 (by decide +kernel)
theorem orb_541_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 480 576 (by decide +kernel)
theorem orb_541_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 576 672 (by decide +kernel)
theorem orb_541_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 541 = true :=
  VSym.of_range' (f := fun i => d.orb i 541) 672 687 (by decide +kernel)
theorem orb_542_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 0 96 (by decide +kernel)
theorem orb_542_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 96 192 (by decide +kernel)
theorem orb_542_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 192 288 (by decide +kernel)
theorem orb_542_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 288 384 (by decide +kernel)
theorem orb_542_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 384 480 (by decide +kernel)
theorem orb_542_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 480 576 (by decide +kernel)
theorem orb_542_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 576 672 (by decide +kernel)
theorem orb_542_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 542 = true :=
  VSym.of_range' (f := fun i => d.orb i 542) 672 687 (by decide +kernel)
theorem orb_543_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 0 96 (by decide +kernel)
theorem orb_543_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 96 192 (by decide +kernel)
theorem orb_543_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 192 288 (by decide +kernel)
theorem orb_543_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 288 384 (by decide +kernel)
theorem orb_543_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 384 480 (by decide +kernel)
theorem orb_543_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 480 576 (by decide +kernel)
theorem orb_543_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 576 672 (by decide +kernel)
theorem orb_543_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 543 = true :=
  VSym.of_range' (f := fun i => d.orb i 543) 672 687 (by decide +kernel)
theorem orb_544_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 0 96 (by decide +kernel)
theorem orb_544_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 96 192 (by decide +kernel)
theorem orb_544_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 192 288 (by decide +kernel)
theorem orb_544_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 288 384 (by decide +kernel)
theorem orb_544_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 384 480 (by decide +kernel)
theorem orb_544_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 480 576 (by decide +kernel)
theorem orb_544_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 576 672 (by decide +kernel)
theorem orb_544_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 544 = true :=
  VSym.of_range' (f := fun i => d.orb i 544) 672 687 (by decide +kernel)
theorem orb_545_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 0 96 (by decide +kernel)
theorem orb_545_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 96 192 (by decide +kernel)
theorem orb_545_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 192 288 (by decide +kernel)
theorem orb_545_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 288 384 (by decide +kernel)
theorem orb_545_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 384 480 (by decide +kernel)
theorem orb_545_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 480 576 (by decide +kernel)
theorem orb_545_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 576 672 (by decide +kernel)
theorem orb_545_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 545 = true :=
  VSym.of_range' (f := fun i => d.orb i 545) 672 687 (by decide +kernel)
theorem orb_546_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 0 96 (by decide +kernel)
theorem orb_546_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 96 192 (by decide +kernel)
theorem orb_546_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 192 288 (by decide +kernel)
theorem orb_546_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 288 384 (by decide +kernel)
theorem orb_546_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 384 480 (by decide +kernel)
theorem orb_546_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 480 576 (by decide +kernel)
theorem orb_546_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 576 672 (by decide +kernel)
theorem orb_546_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 546 = true :=
  VSym.of_range' (f := fun i => d.orb i 546) 672 687 (by decide +kernel)
theorem orb_547_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 0 96 (by decide +kernel)
theorem orb_547_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 96 192 (by decide +kernel)
theorem orb_547_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 192 288 (by decide +kernel)
theorem orb_547_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 288 384 (by decide +kernel)
theorem orb_547_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 384 480 (by decide +kernel)
theorem orb_547_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 480 576 (by decide +kernel)
theorem orb_547_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 576 672 (by decide +kernel)
theorem orb_547_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 547 = true :=
  VSym.of_range' (f := fun i => d.orb i 547) 672 687 (by decide +kernel)
theorem orb_548_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 0 96 (by decide +kernel)
theorem orb_548_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 96 192 (by decide +kernel)
theorem orb_548_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 192 288 (by decide +kernel)
theorem orb_548_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 288 384 (by decide +kernel)
theorem orb_548_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 384 480 (by decide +kernel)
theorem orb_548_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 480 576 (by decide +kernel)
theorem orb_548_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 576 672 (by decide +kernel)
theorem orb_548_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 548 = true :=
  VSym.of_range' (f := fun i => d.orb i 548) 672 687 (by decide +kernel)
end VSym7
