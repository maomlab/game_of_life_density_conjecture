import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2688–2751 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2688 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2689 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2690 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2691 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2692 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2693 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2694 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2695 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2696 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2697 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2698 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2699 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2700 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2701 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2702 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2703 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2704 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2705 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2706 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2707 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2708 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2709 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2710 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2711 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2712 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2713 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2714 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2715 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2716 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2717 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2718 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2719 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2720 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2721 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2722 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2723 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2724 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2725 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2726 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2727 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2728 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2729 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2730 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2731 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2732 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2733 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2734 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2735 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2736 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2737 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2738 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2739 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2740 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2741 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2742 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2743 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2744 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2745 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2746 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2747 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2748 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2749 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2750 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2751 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
