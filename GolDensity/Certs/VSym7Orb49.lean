import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 441..449. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_441_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 0 96 (by decide +kernel)
theorem orb_441_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 96 192 (by decide +kernel)
theorem orb_441_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 192 288 (by decide +kernel)
theorem orb_441_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 288 384 (by decide +kernel)
theorem orb_441_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 384 480 (by decide +kernel)
theorem orb_441_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 480 576 (by decide +kernel)
theorem orb_441_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 576 672 (by decide +kernel)
theorem orb_441_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 441 = true :=
  VSym.of_range' (f := fun i => d.orb i 441) 672 687 (by decide +kernel)
theorem orb_442_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 0 96 (by decide +kernel)
theorem orb_442_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 96 192 (by decide +kernel)
theorem orb_442_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 192 288 (by decide +kernel)
theorem orb_442_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 288 384 (by decide +kernel)
theorem orb_442_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 384 480 (by decide +kernel)
theorem orb_442_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 480 576 (by decide +kernel)
theorem orb_442_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 576 672 (by decide +kernel)
theorem orb_442_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 442 = true :=
  VSym.of_range' (f := fun i => d.orb i 442) 672 687 (by decide +kernel)
theorem orb_443_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 0 96 (by decide +kernel)
theorem orb_443_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 96 192 (by decide +kernel)
theorem orb_443_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 192 288 (by decide +kernel)
theorem orb_443_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 288 384 (by decide +kernel)
theorem orb_443_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 384 480 (by decide +kernel)
theorem orb_443_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 480 576 (by decide +kernel)
theorem orb_443_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 576 672 (by decide +kernel)
theorem orb_443_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 443 = true :=
  VSym.of_range' (f := fun i => d.orb i 443) 672 687 (by decide +kernel)
theorem orb_444_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 0 96 (by decide +kernel)
theorem orb_444_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 96 192 (by decide +kernel)
theorem orb_444_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 192 288 (by decide +kernel)
theorem orb_444_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 288 384 (by decide +kernel)
theorem orb_444_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 384 480 (by decide +kernel)
theorem orb_444_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 480 576 (by decide +kernel)
theorem orb_444_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 576 672 (by decide +kernel)
theorem orb_444_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 444 = true :=
  VSym.of_range' (f := fun i => d.orb i 444) 672 687 (by decide +kernel)
theorem orb_445_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 0 96 (by decide +kernel)
theorem orb_445_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 96 192 (by decide +kernel)
theorem orb_445_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 192 288 (by decide +kernel)
theorem orb_445_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 288 384 (by decide +kernel)
theorem orb_445_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 384 480 (by decide +kernel)
theorem orb_445_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 480 576 (by decide +kernel)
theorem orb_445_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 576 672 (by decide +kernel)
theorem orb_445_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 445 = true :=
  VSym.of_range' (f := fun i => d.orb i 445) 672 687 (by decide +kernel)
theorem orb_446_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 0 96 (by decide +kernel)
theorem orb_446_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 96 192 (by decide +kernel)
theorem orb_446_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 192 288 (by decide +kernel)
theorem orb_446_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 288 384 (by decide +kernel)
theorem orb_446_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 384 480 (by decide +kernel)
theorem orb_446_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 480 576 (by decide +kernel)
theorem orb_446_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 576 672 (by decide +kernel)
theorem orb_446_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 446 = true :=
  VSym.of_range' (f := fun i => d.orb i 446) 672 687 (by decide +kernel)
theorem orb_447_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 0 96 (by decide +kernel)
theorem orb_447_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 96 192 (by decide +kernel)
theorem orb_447_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 192 288 (by decide +kernel)
theorem orb_447_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 288 384 (by decide +kernel)
theorem orb_447_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 384 480 (by decide +kernel)
theorem orb_447_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 480 576 (by decide +kernel)
theorem orb_447_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 576 672 (by decide +kernel)
theorem orb_447_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 447 = true :=
  VSym.of_range' (f := fun i => d.orb i 447) 672 687 (by decide +kernel)
theorem orb_448_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 0 96 (by decide +kernel)
theorem orb_448_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 96 192 (by decide +kernel)
theorem orb_448_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 192 288 (by decide +kernel)
theorem orb_448_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 288 384 (by decide +kernel)
theorem orb_448_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 384 480 (by decide +kernel)
theorem orb_448_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 480 576 (by decide +kernel)
theorem orb_448_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 576 672 (by decide +kernel)
theorem orb_448_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 448 = true :=
  VSym.of_range' (f := fun i => d.orb i 448) 672 687 (by decide +kernel)
theorem orb_449_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 0 96 (by decide +kernel)
theorem orb_449_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 96 192 (by decide +kernel)
theorem orb_449_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 192 288 (by decide +kernel)
theorem orb_449_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 288 384 (by decide +kernel)
theorem orb_449_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 384 480 (by decide +kernel)
theorem orb_449_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 480 576 (by decide +kernel)
theorem orb_449_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 576 672 (by decide +kernel)
theorem orb_449_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 449 = true :=
  VSym.of_range' (f := fun i => d.orb i 449) 672 687 (by decide +kernel)
end VSym7
