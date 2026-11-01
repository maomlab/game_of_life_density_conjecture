import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2752–2815 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2752 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2753 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2754 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2755 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2756 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2757 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2758 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2759 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2760 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2761 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2762 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2763 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2764 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2765 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2766 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2767 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2768 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2769 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2770 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2771 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2772 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2773 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2774 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2775 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2776 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2777 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2778 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2779 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2780 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2781 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2782 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2783 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2784 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2785 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2786 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2787 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2788 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2789 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2790 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2791 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2792 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2793 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2794 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2795 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2796 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2797 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2798 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2799 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2800 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2801 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2802 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2803 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2804 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2805 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2806 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2807 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2808 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2809 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2810 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2811 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2812 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2813 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2814 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2815 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
