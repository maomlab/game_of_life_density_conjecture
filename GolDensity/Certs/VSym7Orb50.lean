import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 450..458. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_450_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 0 96 (by decide +kernel)
theorem orb_450_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 96 192 (by decide +kernel)
theorem orb_450_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 192 288 (by decide +kernel)
theorem orb_450_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 288 384 (by decide +kernel)
theorem orb_450_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 384 480 (by decide +kernel)
theorem orb_450_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 480 576 (by decide +kernel)
theorem orb_450_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 576 672 (by decide +kernel)
theorem orb_450_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 450 = true :=
  VSym.of_range' (f := fun i => d.orb i 450) 672 687 (by decide +kernel)
theorem orb_451_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 0 96 (by decide +kernel)
theorem orb_451_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 96 192 (by decide +kernel)
theorem orb_451_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 192 288 (by decide +kernel)
theorem orb_451_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 288 384 (by decide +kernel)
theorem orb_451_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 384 480 (by decide +kernel)
theorem orb_451_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 480 576 (by decide +kernel)
theorem orb_451_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 576 672 (by decide +kernel)
theorem orb_451_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 451 = true :=
  VSym.of_range' (f := fun i => d.orb i 451) 672 687 (by decide +kernel)
theorem orb_452_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 0 96 (by decide +kernel)
theorem orb_452_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 96 192 (by decide +kernel)
theorem orb_452_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 192 288 (by decide +kernel)
theorem orb_452_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 288 384 (by decide +kernel)
theorem orb_452_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 384 480 (by decide +kernel)
theorem orb_452_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 480 576 (by decide +kernel)
theorem orb_452_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 576 672 (by decide +kernel)
theorem orb_452_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 452 = true :=
  VSym.of_range' (f := fun i => d.orb i 452) 672 687 (by decide +kernel)
theorem orb_453_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 0 96 (by decide +kernel)
theorem orb_453_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 96 192 (by decide +kernel)
theorem orb_453_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 192 288 (by decide +kernel)
theorem orb_453_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 288 384 (by decide +kernel)
theorem orb_453_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 384 480 (by decide +kernel)
theorem orb_453_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 480 576 (by decide +kernel)
theorem orb_453_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 576 672 (by decide +kernel)
theorem orb_453_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 453 = true :=
  VSym.of_range' (f := fun i => d.orb i 453) 672 687 (by decide +kernel)
theorem orb_454_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 0 96 (by decide +kernel)
theorem orb_454_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 96 192 (by decide +kernel)
theorem orb_454_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 192 288 (by decide +kernel)
theorem orb_454_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 288 384 (by decide +kernel)
theorem orb_454_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 384 480 (by decide +kernel)
theorem orb_454_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 480 576 (by decide +kernel)
theorem orb_454_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 576 672 (by decide +kernel)
theorem orb_454_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 454 = true :=
  VSym.of_range' (f := fun i => d.orb i 454) 672 687 (by decide +kernel)
theorem orb_455_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 0 96 (by decide +kernel)
theorem orb_455_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 96 192 (by decide +kernel)
theorem orb_455_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 192 288 (by decide +kernel)
theorem orb_455_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 288 384 (by decide +kernel)
theorem orb_455_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 384 480 (by decide +kernel)
theorem orb_455_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 480 576 (by decide +kernel)
theorem orb_455_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 576 672 (by decide +kernel)
theorem orb_455_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 455 = true :=
  VSym.of_range' (f := fun i => d.orb i 455) 672 687 (by decide +kernel)
theorem orb_456_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 0 96 (by decide +kernel)
theorem orb_456_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 96 192 (by decide +kernel)
theorem orb_456_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 192 288 (by decide +kernel)
theorem orb_456_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 288 384 (by decide +kernel)
theorem orb_456_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 384 480 (by decide +kernel)
theorem orb_456_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 480 576 (by decide +kernel)
theorem orb_456_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 576 672 (by decide +kernel)
theorem orb_456_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 456 = true :=
  VSym.of_range' (f := fun i => d.orb i 456) 672 687 (by decide +kernel)
theorem orb_457_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 0 96 (by decide +kernel)
theorem orb_457_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 96 192 (by decide +kernel)
theorem orb_457_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 192 288 (by decide +kernel)
theorem orb_457_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 288 384 (by decide +kernel)
theorem orb_457_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 384 480 (by decide +kernel)
theorem orb_457_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 480 576 (by decide +kernel)
theorem orb_457_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 576 672 (by decide +kernel)
theorem orb_457_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 457 = true :=
  VSym.of_range' (f := fun i => d.orb i 457) 672 687 (by decide +kernel)
theorem orb_458_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 0 96 (by decide +kernel)
theorem orb_458_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 96 192 (by decide +kernel)
theorem orb_458_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 192 288 (by decide +kernel)
theorem orb_458_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 288 384 (by decide +kernel)
theorem orb_458_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 384 480 (by decide +kernel)
theorem orb_458_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 480 576 (by decide +kernel)
theorem orb_458_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 576 672 (by decide +kernel)
theorem orb_458_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 458 = true :=
  VSym.of_range' (f := fun i => d.orb i 458) 672 687 (by decide +kernel)
end VSym7
