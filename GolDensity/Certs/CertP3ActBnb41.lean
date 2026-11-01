import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2624–2687 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2624 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2625 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2626 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2627 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2628 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2629 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2630 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2631 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2632 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2633 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2634 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2635 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2636 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2637 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2638 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2639 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2640 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2641 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2642 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2643 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2644 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2645 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2646 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2647 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2648 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2649 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2650 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2651 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2652 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2653 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2654 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2655 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2656 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2657 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2658 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2659 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2660 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2661 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2662 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2663 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2664 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2665 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2666 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2667 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2668 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2669 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2670 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2671 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2672 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2673 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2674 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2675 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2676 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2677 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2678 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2679 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2680 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2681 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2682 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2683 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2684 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2685 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2686 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2687 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
