import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2816–2879 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2816 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2817 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2818 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2819 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2820 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2821 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2822 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2823 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2824 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2825 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2826 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2827 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2828 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2829 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2830 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2831 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2832 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2833 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2834 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2835 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2836 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2837 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2838 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2839 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2840 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2841 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2842 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2843 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2844 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2845 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2846 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2847 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2848 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2849 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2850 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2851 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2852 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2853 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2854 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2855 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2856 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2857 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2858 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2859 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2860 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2861 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2862 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2863 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2864 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2865 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2866 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2867 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2868 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2869 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2870 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2871 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2872 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2873 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2874 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2875 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2876 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2877 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2878 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2879 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
