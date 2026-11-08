import GolDensity.Certs.VSym7Data
import GolDensity.VPeriodSym

/-! Orbit checks for vertical period 7: right representatives 639..647. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7

theorem orb_639_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 0 96 (by decide +kernel)
theorem orb_639_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 96 192 (by decide +kernel)
theorem orb_639_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 192 288 (by decide +kernel)
theorem orb_639_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 288 384 (by decide +kernel)
theorem orb_639_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 384 480 (by decide +kernel)
theorem orb_639_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 480 576 (by decide +kernel)
theorem orb_639_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 576 672 (by decide +kernel)
theorem orb_639_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 639 = true :=
  VSym.of_range' (f := fun i => d.orb i 639) 672 687 (by decide +kernel)
theorem orb_640_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 0 96 (by decide +kernel)
theorem orb_640_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 96 192 (by decide +kernel)
theorem orb_640_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 192 288 (by decide +kernel)
theorem orb_640_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 288 384 (by decide +kernel)
theorem orb_640_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 384 480 (by decide +kernel)
theorem orb_640_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 480 576 (by decide +kernel)
theorem orb_640_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 576 672 (by decide +kernel)
theorem orb_640_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 640 = true :=
  VSym.of_range' (f := fun i => d.orb i 640) 672 687 (by decide +kernel)
theorem orb_641_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 0 96 (by decide +kernel)
theorem orb_641_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 96 192 (by decide +kernel)
theorem orb_641_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 192 288 (by decide +kernel)
theorem orb_641_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 288 384 (by decide +kernel)
theorem orb_641_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 384 480 (by decide +kernel)
theorem orb_641_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 480 576 (by decide +kernel)
theorem orb_641_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 576 672 (by decide +kernel)
theorem orb_641_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 641 = true :=
  VSym.of_range' (f := fun i => d.orb i 641) 672 687 (by decide +kernel)
theorem orb_642_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 0 96 (by decide +kernel)
theorem orb_642_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 96 192 (by decide +kernel)
theorem orb_642_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 192 288 (by decide +kernel)
theorem orb_642_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 288 384 (by decide +kernel)
theorem orb_642_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 384 480 (by decide +kernel)
theorem orb_642_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 480 576 (by decide +kernel)
theorem orb_642_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 576 672 (by decide +kernel)
theorem orb_642_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 642 = true :=
  VSym.of_range' (f := fun i => d.orb i 642) 672 687 (by decide +kernel)
theorem orb_643_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 0 96 (by decide +kernel)
theorem orb_643_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 96 192 (by decide +kernel)
theorem orb_643_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 192 288 (by decide +kernel)
theorem orb_643_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 288 384 (by decide +kernel)
theorem orb_643_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 384 480 (by decide +kernel)
theorem orb_643_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 480 576 (by decide +kernel)
theorem orb_643_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 576 672 (by decide +kernel)
theorem orb_643_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 643 = true :=
  VSym.of_range' (f := fun i => d.orb i 643) 672 687 (by decide +kernel)
theorem orb_644_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 0 96 (by decide +kernel)
theorem orb_644_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 96 192 (by decide +kernel)
theorem orb_644_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 192 288 (by decide +kernel)
theorem orb_644_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 288 384 (by decide +kernel)
theorem orb_644_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 384 480 (by decide +kernel)
theorem orb_644_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 480 576 (by decide +kernel)
theorem orb_644_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 576 672 (by decide +kernel)
theorem orb_644_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 644 = true :=
  VSym.of_range' (f := fun i => d.orb i 644) 672 687 (by decide +kernel)
theorem orb_645_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 0 96 (by decide +kernel)
theorem orb_645_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 96 192 (by decide +kernel)
theorem orb_645_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 192 288 (by decide +kernel)
theorem orb_645_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 288 384 (by decide +kernel)
theorem orb_645_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 384 480 (by decide +kernel)
theorem orb_645_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 480 576 (by decide +kernel)
theorem orb_645_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 576 672 (by decide +kernel)
theorem orb_645_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 645 = true :=
  VSym.of_range' (f := fun i => d.orb i 645) 672 687 (by decide +kernel)
theorem orb_646_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 0 96 (by decide +kernel)
theorem orb_646_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 96 192 (by decide +kernel)
theorem orb_646_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 192 288 (by decide +kernel)
theorem orb_646_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 288 384 (by decide +kernel)
theorem orb_646_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 384 480 (by decide +kernel)
theorem orb_646_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 480 576 (by decide +kernel)
theorem orb_646_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 576 672 (by decide +kernel)
theorem orb_646_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 646 = true :=
  VSym.of_range' (f := fun i => d.orb i 646) 672 687 (by decide +kernel)
theorem orb_647_0 : ∀ i, 0 ≤ i → i < 96 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 0 96 (by decide +kernel)
theorem orb_647_1 : ∀ i, 96 ≤ i → i < 192 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 96 192 (by decide +kernel)
theorem orb_647_2 : ∀ i, 192 ≤ i → i < 288 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 192 288 (by decide +kernel)
theorem orb_647_3 : ∀ i, 288 ≤ i → i < 384 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 288 384 (by decide +kernel)
theorem orb_647_4 : ∀ i, 384 ≤ i → i < 480 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 384 480 (by decide +kernel)
theorem orb_647_5 : ∀ i, 480 ≤ i → i < 576 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 480 576 (by decide +kernel)
theorem orb_647_6 : ∀ i, 576 ≤ i → i < 672 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 576 672 (by decide +kernel)
theorem orb_647_7 : ∀ i, 672 ≤ i → i < 687 → d.orb i 647 = true :=
  VSym.of_range' (f := fun i => d.orb i 647) 672 687 (by decide +kernel)
end VSym7
