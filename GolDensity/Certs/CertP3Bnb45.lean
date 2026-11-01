import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2880–2943 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2880 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2881 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2882 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2883 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2884 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2885 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2886 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2887 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2888 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2889 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2890 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2891 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2892 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2893 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2894 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2895 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2896 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2897 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2898 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2899 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2900 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2901 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2902 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2903 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2904 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2905 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2906 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2907 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2908 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2909 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2910 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2911 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2912 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2913 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2914 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2915 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2916 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2917 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2918 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2919 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2920 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2921 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2922 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2923 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2924 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2925 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2926 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2927 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2928 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2929 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2930 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2931 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2932 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2933 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2934 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2935 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2936 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2937 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2938 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2939 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2940 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2941 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2942 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2943 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
